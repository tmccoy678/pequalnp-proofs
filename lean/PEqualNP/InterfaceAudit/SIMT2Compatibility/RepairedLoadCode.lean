import PEqualNP.InterfaceAudit.SIMT2Compatibility.RepairedInterpreterRelation

/-!
# First concrete phase of the repaired SIM-T2 interpreter

`program` implements only the `loadCode` phase.  It counts the unary
program-length prefix, consumes the delimiter, reverses exactly that many
program bits onto `codeLeft`, and enters `parseHeader`, leaving the remaining
header-plus-input suffix untouched.  Every later phase still halts.
-/

namespace PEqualNP.InterfaceAudit.SIMT2Compatibility.RepairedLoadCode

open Turing PEqualNP.Library.Universal
open PEqualNP.InterfaceAudit.SIMT2Compatibility.RepairedAnatomy

def counting (s : Control) : Bool := decide (s.branch = 0)
def copying (s : Control) : Bool := decide (s.branch = 1)
def sawTrue (s : Control) : Bool := decide (s.carried = some true)
def sawSome (s : Control) : Bool := s.carried.isSome

def countStep : TM2.Stmt Symbol Phase Control :=
  .pop .source (fun s o => { s with carried := o })
    (.branch sawTrue
      (.push .workTmp (fun _ => Sum.inl true)
        (.load (fun s => { s with carried := none }) (.goto fun _ => .loadCode)))
      (.branch sawSome
        (.load (fun s => { s with carried := none, branch := 1 })
          (.goto fun _ => .loadCode))
        .halt))

def copyStep : TM2.Stmt Symbol Phase Control :=
  .pop .workTmp (fun s o => { s with flag := o.isSome })
    (.branch (fun s => s.flag)
      (.pop .source (fun s o => { s with carried := o })
        (.branch sawSome
          (.push .codeLeft (fun s => Sum.inl (s.carried.getD false))
            (.load (fun s => { s with flag := false, carried := none })
              (.goto fun _ => .loadCode)))
          .halt))
      (.load (fun s => { s with flag := false, branch := 0 })
        (.goto fun _ => .parseHeader)))

def loadStep : TM2.Stmt Symbol Phase Control :=
  .branch counting countStep (.branch copying copyStep .halt)

def lastHeaderField (s : Control) : Bool := decide (s.branch = 4)

def advanceBranch (b : Fin 8) : Fin 8 :=
  ⟨(b.val + 1) % 8, Nat.mod_lt _ (by decide)⟩

def advanceHeaderControl (s : Control) : Control :=
  ⟨false, none, advanceBranch s.branch⟩

def headerStep : TM2.Stmt Symbol Phase Control :=
  .pop .source (fun s o => { s with carried := o })
    (.branch sawTrue
      (.push .header (fun _ => Sum.inl true)
        (.load (fun s => { s with carried := none })
          (.goto fun _ => .parseHeader)))
      (.branch sawSome
        (.push .header (fun _ => Sum.inl false)
          (.branch lastHeaderField
            (.load (fun _ => ⟨false, none, 0⟩) (.goto fun _ => .seekPc))
            (.load advanceHeaderControl (.goto fun _ => .parseHeader))))
        .halt))

/-! ## `seekPc`: restore code, read the saved program counter, and position the zipper -/

def readInternal : Option (Bool ⊕ Bool) → Option Bool
  | some (Sum.inl b) => some b
  | _ => none

def branchIs (n : Fin 8) (s : Control) : Bool := decide (s.branch = n)

/-- Branch zero with a clear flag restores the reversed code body. -/
def restoringCode (s : Control) : Bool := branchIs 0 s && !s.flag

/-- After code restoration, branch zero with a set flag starts the reversed header scan. -/
def scanningHeader (s : Control) : Bool :=
  (branchIs 0 s && s.flag) || branchIs 1 s || branchIs 2 s ||
    branchIs 3 s || branchIs 4 s || branchIs 5 s

def restoringHeader (s : Control) : Bool := branchIs 6 s
def seekingInstruction (s : Control) : Bool := branchIs 7 s
def scanningPcField (s : Control) : Bool := branchIs 4 s
def lastReversedHeaderField (s : Control) : Bool := branchIs 5 s
def atInstructionStart (s : Control) : Bool := s.carried.isNone

def restoreCodeStep : TM2.Stmt Symbol Phase Control :=
  .pop .codeLeft (fun s o => { s with carried := readInternal o })
    (.branch sawSome
      (.push .codeRight (fun s => Sum.inl (s.carried.getD false))
        (.load (fun s => { s with carried := none }) (.goto fun _ => .seekPc)))
      (.load (fun s => { s with flag := true, carried := none })
        (.goto fun _ => .seekPc)))

def advanceSeekHeader (s : Control) : Control :=
  { s with carried := none, branch := advanceBranch s.branch }

def scanHeaderStep : TM2.Stmt Symbol Phase Control :=
  .pop .header (fun s o => { s with carried := readInternal o })
    (.branch sawSome
      (.push .work (fun s => Sum.inl (s.carried.getD false))
        (.branch sawTrue
          (.branch scanningPcField
            (.push .workTmp (fun _ => Sum.inl true)
              (.load (fun s => { s with carried := none })
                (.goto fun _ => .seekPc)))
            (.load (fun s => { s with carried := none })
              (.goto fun _ => .seekPc)))
          (.branch scanningPcField
            (.pop .workTmp (fun s _ => s)
              (.load advanceSeekHeader (.goto fun _ => .seekPc)))
            (.load advanceSeekHeader (.goto fun _ => .seekPc)))))
      (.branch lastReversedHeaderField
        (.load (fun s => { s with flag := false, carried := none, branch := 6 })
          (.goto fun _ => .seekPc))
        .halt))

def restoreHeaderStep : TM2.Stmt Symbol Phase Control :=
  .pop .work (fun s o => { s with carried := readInternal o })
    (.branch sawSome
      (.push .header (fun s => Sum.inl (s.carried.getD false))
        (.load (fun s => { s with carried := none }) (.goto fun _ => .seekPc)))
      (.load (fun _ => ⟨false, none, 7⟩) (.goto fun _ => .seekPc)))

def beginInstructionScan : TM2.Stmt Symbol Phase Control :=
  .pop .workTmp (fun s o => { s with flag := o.isSome })
    (.branch (fun s => s.flag)
      (.load (fun s => { s with flag := false, carried := some false })
        (.goto fun _ => .seekPc))
      (.load (fun _ => initialControl) (.goto fun _ => .decodeInstruction)))

def scanInstructionBody : TM2.Stmt Symbol Phase Control :=
  .pop .codeRight (fun s o => { s with carried := readInternal o })
    (.branch sawSome
      (.push .codeLeft (fun s => Sum.inl (s.carried.getD false))
        (.branch sawTrue
          (.load (fun s => { s with flag := false }) (.goto fun _ => .seekPc))
          (.branch (fun s => s.flag)
            (.load (fun s => { s with flag := false, carried := none })
              (.goto fun _ => .seekPc))
            (.load (fun s => { s with flag := true }) (.goto fun _ => .seekPc)))))
      (.load (fun s => { s with flag := false, carried := none })
        (.goto fun _ => .seekPc)))

def seekInstructionStep : TM2.Stmt Symbol Phase Control :=
  .branch atInstructionStart beginInstructionScan scanInstructionBody

def seekStep : TM2.Stmt Symbol Phase Control :=
  .branch restoringCode restoreCodeStep
    (.branch scanningHeader scanHeaderStep
      (.branch restoringHeader restoreHeaderStep
        (.branch seekingInstruction seekInstructionStep .halt)))

def program : Phase → TM2.Stmt Symbol Phase Control
  | .loadCode => loadStep
  | .parseHeader => headerStep
  | .seekPc => seekStep
  | _ => .halt

def machine : FinTM2 where
  K := Stack
  k₀ := .source
  k₁ := .output
  Γ := Symbol
  Λ := Phase
  main := .loadCode
  σ := Control
  initialState := initialControl
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := program

def tapeState (src : List Bool) (left : List (Bool ⊕ Bool))
    (counter : List (Bool ⊕ Bool)) : ∀ k : Stack, List (Symbol k)
  | .source => src
  | .codeLeft => left
  | .workTmp => counter
  | _ => []

@[simp] theorem tapeState_source (src : List Bool) (left counter : List (Bool ⊕ Bool)) :
    tapeState src left counter .source = src := rfl

@[simp] theorem tapeState_codeLeft (src : List Bool) (left counter : List (Bool ⊕ Bool)) :
    tapeState src left counter .codeLeft = left := rfl

@[simp] theorem tapeState_workTmp (src : List Bool) (left counter : List (Bool ⊕ Bool)) :
    tapeState src left counter .workTmp = counter := rfl

@[simp] theorem tapeState_other_empty (src : List Bool) (left counter : List (Bool ⊕ Bool)) :
    tapeState src left counter .output = [] := rfl

@[simp] theorem tapeState_set_source (src src' : List Bool)
    (left counter : List (Bool ⊕ Bool)) :
    Function.update (tapeState src left counter) .source src' =
      tapeState src' left counter := by
  funext k
  cases k <;> simp [tapeState]

@[simp] theorem tapeState_set_workTmp (src : List Bool)
    (left counter counter' : List (Bool ⊕ Bool)) :
    Function.update (tapeState src left counter) .workTmp counter' =
      tapeState src left counter' := by
  funext k
  cases k <;> simp [tapeState]

@[simp] theorem tapeState_set_codeLeft (src : List Bool)
    (left left' counter : List (Bool ⊕ Bool)) :
    Function.update (tapeState src left counter) .codeLeft left' =
      tapeState src left' counter := by
  funext k
  cases k <;> simp [tapeState]

/- `TM2.stepAux` performs its stack updates with the machine's stored
`DecidableEq` instance. Naming the three update laws with that exact instance
keeps the transition proofs independent of proof-irrelevance simplification. -/
theorem machine_set_source (src src' : List Bool)
    (left counter : List (Bool ⊕ Bool)) :
    @Function.update Stack (fun k => List (Symbol k)) machine.decidableEqK
      (tapeState src left counter) .source src' = tapeState src' left counter := by
  funext k
  cases k <;> simp [Function.update, tapeState]

theorem machine_set_workTmp (src : List Bool)
    (left counter counter' : List (Bool ⊕ Bool)) :
    @Function.update Stack (fun k => List (Symbol k)) machine.decidableEqK
      (tapeState src left counter) .workTmp counter' = tapeState src left counter' := by
  funext k
  cases k <;> simp [Function.update, tapeState]

theorem machine_set_codeLeft (src : List Bool)
    (left left' counter : List (Bool ⊕ Bool)) :
    @Function.update Stack (fun k => List (Symbol k)) machine.decidableEqK
      (tapeState src left counter) .codeLeft left' = tapeState src left' counter := by
  funext k
  cases k <;> simp [Function.update, tapeState]

abbrev Cfg : Type := machine.Cfg

def cfg (src : List Bool) (left : List (Bool ⊕ Bool))
    (counter : List (Bool ⊕ Bool)) (s : Control) : Cfg :=
  ⟨some .loadCode, s, tapeState src left counter⟩

def control (branch : Fin 8) : Control := ⟨false, none, branch⟩

def haltedCopyControl : Control := ⟨true, none, 1⟩

def tagBits (w : List Bool) : List (Bool ⊕ Bool) := w.map Sum.inl

def fieldRev (n : ℕ) : List (Bool ⊕ Bool) :=
  Sum.inl false :: List.replicate (n + 1) (Sum.inl true)

def headerTapeState (src : List Bool) (left header : List (Bool ⊕ Bool)) :
    ∀ k : Stack, List (Symbol k) :=
  @Function.update Stack (fun k => List (Symbol k)) machine.decidableEqK
    (tapeState src left []) .header header

def headerCfg (src : List Bool) (left header : List (Bool ⊕ Bool))
    (branch : Fin 8) : Cfg :=
  ⟨some .parseHeader, control branch, headerTapeState src left header⟩

def seekCfg (src : List Bool) (left header : List (Bool ⊕ Bool)) : Cfg :=
  ⟨some .seekPc, control 0, headerTapeState src left header⟩

@[simp] theorem headerTapeState_source (src : List Bool)
    (left header : List (Bool ⊕ Bool)) :
    headerTapeState src left header .source = src := by
  simp [headerTapeState, Function.update, tapeState]

@[simp] theorem headerTapeState_header (src : List Bool)
    (left header : List (Bool ⊕ Bool)) :
    headerTapeState src left header .header = header := by
  simp [headerTapeState, Function.update]

theorem headerTapeState_nil (src : List Bool)
    (left : List (Bool ⊕ Bool)) :
    headerTapeState src left [] = tapeState src left [] := by
  funext k
  cases k <;> simp [headerTapeState, Function.update, tapeState]

theorem machine_header_set_source (src src' : List Bool)
    (left header : List (Bool ⊕ Bool)) :
    @Function.update Stack (fun k => List (Symbol k)) machine.decidableEqK
      (headerTapeState src left header) .source src' =
      headerTapeState src' left header := by
  funext k
  cases k <;> simp [headerTapeState, Function.update, tapeState]

theorem machine_header_set_header (src : List Bool)
    (left header header' : List (Bool ⊕ Bool)) :
    @Function.update Stack (fun k => List (Symbol k)) machine.decidableEqK
      (headerTapeState src left header) .header header' =
      headerTapeState src left header' := by
  funext k
  cases k <;> simp [headerTapeState, Function.update, tapeState]

theorem replicate_append_same (n : ℕ) (a : α) (l : List α) :
    List.replicate n a ++ a :: l = a :: (List.replicate n a ++ l) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [List.replicate_succ, List.cons_append, ih]

theorem count_true (src : List Bool) (left counter : List (Bool ⊕ Bool)) :
    machine.step (cfg (true :: src) left counter (control 0)) =
      some (cfg src left (Sum.inl true :: counter) (control 0)) := by
  simp [machine, program, loadStep, counting, copying, countStep, cfg,
    control, TM2.step, TM2.stepAux, sawTrue, sawSome]
  rw [machine_set_source, machine_set_workTmp]
  simp [tapeState]
  rfl

theorem count_delimiter (src : List Bool) (left counter : List (Bool ⊕ Bool)) :
    machine.step (cfg (false :: src) left counter (control 0)) =
      some (cfg src left counter (control 1)) := by
  simp [machine, program, loadStep, counting, copying, countStep, cfg,
    control, TM2.step, TM2.stepAux, sawTrue, sawSome]
  rw [machine_set_source]
  rfl

theorem count_malformed (left counter : List (Bool ⊕ Bool)) :
    machine.step (cfg [] left counter (control 0)) =
      some ⟨none, control 0, tapeState [] left counter⟩ := by
  simp [machine, program, loadStep, counting, copying, countStep, cfg,
    control, TM2.step, TM2.stepAux, sawTrue, sawSome]
  rw [machine_set_source]
  rfl

theorem copy_bit (b : Bool) (src : List Bool) (left : List (Bool ⊕ Bool))
    (counter : List (Bool ⊕ Bool)) :
    machine.step (cfg (b :: src) left (Sum.inl true :: counter) (control 1)) =
      some (cfg src (Sum.inl b :: left) counter (control 1)) := by
  cases b <;>
    simp [machine, program, loadStep, counting, copying, copyStep, cfg,
      control, TM2.step, TM2.stepAux, sawSome] <;>
    rw [machine_set_workTmp, machine_set_source, machine_set_codeLeft] <;>
    simp [tapeState]
  all_goals rfl

theorem copy_done (src : List Bool) (left : List (Bool ⊕ Bool)) :
    machine.step (cfg src left [] (control 1)) =
      some ⟨some .parseHeader, control 0, tapeState src left []⟩ := by
  simp [machine, program, loadStep, counting, copying, copyStep, cfg,
    control, TM2.step, TM2.stepAux]
  rw [machine_set_workTmp]
  rfl

theorem copy_malformed (left : List (Bool ⊕ Bool))
    (counter : List (Bool ⊕ Bool)) :
    machine.step (cfg [] left (Sum.inl true :: counter) (control 1)) =
      some ⟨none, haltedCopyControl, tapeState [] left counter⟩ := by
  simp [machine, program, loadStep, counting, copying, copyStep, cfg,
    control, haltedCopyControl,
    TM2.step, TM2.stepAux, sawSome]
  rw [machine_set_workTmp, machine_set_source]
  simp [tapeState]
  rfl

theorem parse_true (src : List Bool) (left header : List (Bool ⊕ Bool))
    (branch : Fin 8) :
    machine.step (headerCfg (true :: src) left header branch) =
      some (headerCfg src left (Sum.inl true :: header) branch) := by
  simp [machine, program, headerStep, headerCfg, control, sawTrue, sawSome,
    TM2.step, TM2.stepAux]
  rw [machine_header_set_source, machine_header_set_header]
  rfl

theorem parse_false_continue (src : List Bool)
    (left header : List (Bool ⊕ Bool)) (branch : Fin 8)
    (h : branch ≠ 4) :
    machine.step (headerCfg (false :: src) left header branch) =
      some (headerCfg src left (Sum.inl false :: header)
        (advanceBranch branch)) := by
  simp [machine, program, headerStep, headerCfg, control, sawTrue, sawSome,
    lastHeaderField, h, advanceHeaderControl, TM2.step, TM2.stepAux]
  rw [machine_header_set_source, machine_header_set_header]
  rfl

theorem parse_false_done (src : List Bool)
    (left header : List (Bool ⊕ Bool)) :
    machine.step (headerCfg (false :: src) left header 4) =
      some (seekCfg src left (Sum.inl false :: header)) := by
  simp [machine, program, headerStep, headerCfg, seekCfg, control, sawTrue,
    sawSome, lastHeaderField, TM2.step, TM2.stepAux]
  rw [machine_header_set_source, machine_header_set_header]
  rfl

theorem parse_malformed (left header : List (Bool ⊕ Bool))
    (branch : Fin 8) :
    machine.step (headerCfg [] left header branch) =
      some ⟨none, control branch, headerTapeState [] left header⟩ := by
  simp [machine, program, headerStep, headerCfg, control, sawTrue, sawSome,
    TM2.step, TM2.stepAux]
  rw [machine_header_set_source]
  rfl

theorem parse_true_loop (n : ℕ) (rest : List Bool)
    (left header : List (Bool ⊕ Bool)) (branch : Fin 8) :
    (flip bind machine.step)^[n]
      (some (headerCfg (List.replicate n true ++ rest) left header branch)) =
    some (headerCfg rest left
      (List.replicate n (Sum.inl true) ++ header) branch) := by
  induction n generalizing header with
  | zero => rfl
  | succ n ih =>
      rw [List.replicate_succ, List.cons_append,
        Function.iterate_succ_apply]
      change (flip bind machine.step)^[n]
        (machine.step (headerCfg
          (true :: (List.replicate n true ++ rest)) left header branch)) = _
      rw [parse_true]
      rw [ih (Sum.inl true :: header)]
      simp [List.replicate_succ]
      exact congrArg (fun h => headerCfg rest left h branch)
        (replicate_append_same n (Sum.inl true : Bool ⊕ Bool) header)

theorem parse_field_continue (n : ℕ) (rest : List Bool)
    (left header : List (Bool ⊕ Bool)) (branch : Fin 8)
    (h : branch ≠ 4) :
    (flip bind machine.step)^[(encN n).length]
      (some (headerCfg (encN n ++ rest) left header branch)) =
    some (headerCfg rest left (fieldRev n ++ header)
      (advanceBranch branch)) := by
  rw [show (encN n).length = 1 + (n + 1) by simp [encN, un]; omega]
  rw [Function.iterate_add_apply]
  rw [show encN n ++ rest =
      List.replicate (n + 1) true ++ false :: rest by
        simp [encN, un, List.append_assoc]]
  rw [parse_true_loop]
  change machine.step (headerCfg (false :: rest) left
    (List.replicate (n + 1) (Sum.inl true) ++ header) branch) = _
  rw [parse_false_continue _ _ _ _ h]
  rfl

theorem parse_field_done (n : ℕ) (rest : List Bool)
    (left header : List (Bool ⊕ Bool)) :
    (flip bind machine.step)^[(encN n).length]
      (some (headerCfg (encN n ++ rest) left header 4)) =
    some (seekCfg rest left (fieldRev n ++ header)) := by
  rw [show (encN n).length = 1 + (n + 1) by simp [encN, un]; omega]
  rw [Function.iterate_add_apply]
  rw [show encN n ++ rest =
      List.replicate (n + 1) true ++ false :: rest by
        simp [encN, un, List.append_assoc]]
  rw [parse_true_loop]
  change machine.step (headerCfg (false :: rest) left
    (List.replicate (n + 1) (Sum.inl true) ++ header) 4) = _
  rw [parse_false_done]
  rfl

theorem iter_trans {a b : ℕ} {q q' q'' : Cfg}
    (h₁ : (flip bind machine.step)^[a] (some q) = some q')
    (h₂ : (flip bind machine.step)^[b] (some q') = some q'') :
    (flip bind machine.step)^[b + a] (some q) = some q'' := by
  rw [Function.iterate_add_apply, h₁, h₂]

def headerBits (c : Code) : List Bool :=
  encNs [c.nstk, c.pc₀, c.state₀, c.kin, c.kout]

/-- Parse exactly the five public header fields, preserve raw `x` on `source`,
and enter `seekPc`. -/
theorem parseHeader_run (c : Code) (x : List Bool)
    (left : List (Bool ⊕ Bool)) :
    (flip bind machine.step)^[(headerBits c).length]
      (some (headerCfg (headerBits c ++ x) left [] 0)) =
    some (seekCfg x left (tagBits (headerBits c)).reverse) := by
  have h0 := parse_field_continue c.nstk
    (encN c.pc₀ ++ encN c.state₀ ++ encN c.kin ++ encN c.kout ++ x)
    left [] (0 : Fin 8) (by decide)
  have h1 := parse_field_continue c.pc₀
    (encN c.state₀ ++ encN c.kin ++ encN c.kout ++ x)
    left (fieldRev c.nstk) (1 : Fin 8) (by decide)
  have h2 := parse_field_continue c.state₀
    (encN c.kin ++ encN c.kout ++ x)
    left (fieldRev c.pc₀ ++ fieldRev c.nstk) (2 : Fin 8) (by decide)
  have h3 := parse_field_continue c.kin
    (encN c.kout ++ x) left
    (fieldRev c.state₀ ++ fieldRev c.pc₀ ++ fieldRev c.nstk)
    (3 : Fin 8) (by decide)
  have h4 := parse_field_done c.kout x left
    (fieldRev c.kin ++ fieldRev c.state₀ ++ fieldRev c.pc₀ ++
      fieldRev c.nstk)
  have h0' :
      (flip bind machine.step)^[(encN c.nstk).length]
        (some (headerCfg
          (encN c.nstk ++ encN c.pc₀ ++ encN c.state₀ ++ encN c.kin ++
            encN c.kout ++ x) left [] 0)) =
      some (headerCfg
        (encN c.pc₀ ++ encN c.state₀ ++ encN c.kin ++ encN c.kout ++ x)
        left (fieldRev c.nstk) 1) := by
    simpa [advanceBranch, List.append_assoc] using h0
  have h1' :
      (flip bind machine.step)^[(encN c.pc₀).length]
        (some (headerCfg
          (encN c.pc₀ ++ encN c.state₀ ++ encN c.kin ++ encN c.kout ++ x)
          left (fieldRev c.nstk) 1)) =
      some (headerCfg (encN c.state₀ ++ encN c.kin ++ encN c.kout ++ x)
        left (fieldRev c.pc₀ ++ fieldRev c.nstk) 2) := by
    simpa [advanceBranch, List.append_assoc] using h1
  have h2' :
      (flip bind machine.step)^[(encN c.state₀).length]
        (some (headerCfg
          (encN c.state₀ ++ encN c.kin ++ encN c.kout ++ x)
          left (fieldRev c.pc₀ ++ fieldRev c.nstk) 2)) =
      some (headerCfg (encN c.kin ++ encN c.kout ++ x) left
        (fieldRev c.state₀ ++ fieldRev c.pc₀ ++ fieldRev c.nstk) 3) := by
    simpa [advanceBranch, List.append_assoc] using h2
  have h3' :
      (flip bind machine.step)^[(encN c.kin).length]
        (some (headerCfg (encN c.kin ++ encN c.kout ++ x) left
          (fieldRev c.state₀ ++ fieldRev c.pc₀ ++ fieldRev c.nstk) 3)) =
      some (headerCfg (encN c.kout ++ x) left
        (fieldRev c.kin ++ fieldRev c.state₀ ++ fieldRev c.pc₀ ++
          fieldRev c.nstk) 4) := by
    simpa [advanceBranch, List.append_assoc] using h3
  have h01 := iter_trans h0' h1'
  have h012 := iter_trans h01 h2'
  have h0123 := iter_trans h012 h3'
  have h01234 := iter_trans h0123 h4
  simpa [headerBits, encNs, encN, un, tagBits, fieldRev,
    advanceBranch, List.map_append, List.reverse_append,
    List.append_assoc, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using h01234

theorem parseHeader_run_from_tape (c : Code) (x : List Bool)
    (left : List (Bool ⊕ Bool)) :
    (flip bind machine.step)^[(headerBits c).length]
      (some ⟨some .parseHeader, control 0,
        tapeState (headerBits c ++ x) left []⟩) =
    some (seekCfg x left (tagBits (headerBits c)).reverse) := by
  rw [← headerTapeState_nil]
  exact parseHeader_run c x left

/-- Counting the unary length prefix takes exactly one machine step per `true`
plus the delimiter step. -/
theorem count_loop (n : ℕ) (rest : List Bool) (left counter : List (Bool ⊕ Bool)) :
    (flip bind machine.step)^[n + 1]
      (some (cfg (List.replicate n true ++ false :: rest) left counter (control 0))) =
    some (cfg rest left (List.replicate n (Sum.inl true) ++ counter) (control 1)) := by
  induction n generalizing counter with
  | zero =>
      change flip bind machine.step
          (some (cfg (false :: rest) left counter (control 0))) = _
      simp only [flip]
      exact count_delimiter rest left counter
  | succ n ih =>
      rw [List.replicate_succ, List.cons_append, Nat.succ_add,
        Function.iterate_succ_apply]
      change (flip bind machine.step)^[n + 1]
          (machine.step (cfg (true :: (List.replicate n true ++ false :: rest))
            left counter (control 0))) = _
      rw [count_true]
      have h := ih (Sum.inl true :: counter)
      rw [h]
      rw [replicate_append_same]
      rfl

/-- Copying a program body consumes exactly one step per bit plus the final
transition to `parseHeader`; the unread suffix is untouched. -/
theorem copy_loop (bits rest : List Bool) (left : List (Bool ⊕ Bool)) :
    (flip bind machine.step)^[bits.length + 1]
      (some (cfg (bits ++ rest) left
        (List.replicate bits.length (Sum.inl true)) (control 1))) =
    some ⟨some .parseHeader, control 0,
      tapeState rest ((bits.map Sum.inl).reverse ++ left) []⟩ := by
  induction bits generalizing left with
  | nil =>
      change flip bind machine.step (some (cfg rest left [] (control 1))) = _
      change machine.step (cfg rest left [] (control 1)) = _
      exact copy_done rest left
  | cons b bits ih =>
      rw [List.length_cons, List.replicate_succ, Nat.succ_add,
        Function.iterate_succ_apply]
      change (flip bind machine.step)^[bits.length + 1]
        (machine.step (cfg (b :: (bits ++ rest)) left
          (Sum.inl true :: List.replicate bits.length (Sum.inl true))
          (control 1))) = _
      rw [copy_bit]
      rw [ih (Sum.inl b :: left)]
      simp [List.reverse_cons, List.append_assoc]

/-- The complete checked `loadCode` phase: count the unary length prefix, copy
exactly the named program body, preserve the raw suffix, and enter
`parseHeader`. -/
theorem loadCode_run (bits rest : List Bool) :
    (flip bind machine.step)^[(bits.length + 1) + (bits.length + 1)]
      (some (cfg
        (List.replicate bits.length true ++ false :: bits ++ rest)
        [] [] (control 0))) =
    some ⟨some .parseHeader, control 0,
      tapeState rest (bits.map Sum.inl).reverse []⟩ := by
  rw [Function.iterate_add_apply]
  have hcount := count_loop bits.length (bits ++ rest) [] []
  rw [show List.replicate bits.length true ++ false :: bits ++ rest =
      List.replicate bits.length true ++ false :: (bits ++ rest) by
        simp only [List.cons_append, List.append_assoc]]
  rw [hcount]
  simpa using copy_loop bits rest []

/-- Specialization to the public upstream encoding. The raw runtime input `x`
is part of the untouched suffix, after the five encoded header fields. -/
theorem loadCode_encCode (c : Code) (x : List Bool) :
    (flip bind machine.step)^[2 * (encP c.prog).length + 2]
      (some (cfg (encCode c ++ x) [] [] (control 0))) =
    some ⟨some .parseHeader, control 0,
      tapeState (encNs [c.nstk, c.pc₀, c.state₀, c.kin, c.kout] ++ x)
        ((encP c.prog).map Sum.inl).reverse []⟩ := by
  rw [show 2 * (encP c.prog).length + 2 =
      ((encP c.prog).length + 1) + ((encP c.prog).length + 1) by omega]
  rw [show encCode c ++ x =
      List.replicate (encP c.prog).length true ++
        false :: encP c.prog ++
          (encNs [c.nstk, c.pc₀, c.state₀, c.kin, c.kout] ++ x) by
        simp [encCode, pairB, un, List.append_assoc]]
  exact loadCode_run (encP c.prog)
    (encNs [c.nstk, c.pc₀, c.state₀, c.kin, c.kout] ++ x)

/-- The first two concrete phases composed on the literal public input:
load the code, parse all five header fields, preserve raw `x`, and enter
`seekPc`. -/
theorem loadAndParseHeader_encCode (c : Code) (x : List Bool) :
    (flip bind machine.step)^[
        (headerBits c).length + (2 * (encP c.prog).length + 2)]
      (some (cfg (encCode c ++ x) [] [] (control 0))) =
    some (seekCfg x ((encP c.prog).map Sum.inl).reverse
      (tagBits (headerBits c)).reverse) := by
  apply iter_trans (loadCode_encCode c x)
  simpa [headerBits] using
    parseHeader_run_from_tape c x ((encP c.prog).map Sum.inl).reverse

end PEqualNP.InterfaceAudit.SIMT2Compatibility.RepairedLoadCode

#print axioms PEqualNP.InterfaceAudit.SIMT2Compatibility.RepairedLoadCode.count_loop
#print axioms PEqualNP.InterfaceAudit.SIMT2Compatibility.RepairedLoadCode.copy_loop
#print axioms PEqualNP.InterfaceAudit.SIMT2Compatibility.RepairedLoadCode.loadCode_run
#print axioms PEqualNP.InterfaceAudit.SIMT2Compatibility.RepairedLoadCode.loadCode_encCode
#print axioms PEqualNP.InterfaceAudit.SIMT2Compatibility.RepairedLoadCode.parseHeader_run
#print axioms PEqualNP.InterfaceAudit.SIMT2Compatibility.RepairedLoadCode.loadAndParseHeader_encCode

