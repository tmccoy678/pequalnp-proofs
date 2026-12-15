import PEqualNP.InterfaceAudit.SIMT2Compatibility.RepairedLoadCode

/-!
# Checked `seekPc` phase of the repaired SIM-T2 interpreter

This module proves the third concrete phase.  Starting at the boundary produced
by `parseHeader`, the machine:

1. restores the reversed program body from `codeLeft` to `codeRight`;
2. reads the reversed five-field header and retains exactly `pc₀` unary counter
   tokens;
3. restores the header unchanged;
4. moves exactly the first `pc₀` complete encoded instructions across the code
   zipper; and
5. enters `decodeInstruction` with the target suffix at `codeRight`.

Raw input remains untouched on `source`.  No new stack or unbounded finite
control is introduced.
-/

namespace PEqualNP.InterfaceAudit.SIMT2Compatibility.RepairedSeekPc

open Turing PEqualNP.Library.Universal
open PEqualNP.InterfaceAudit.SIMT2Compatibility.RepairedAnatomy
open PEqualNP.InterfaceAudit.SIMT2Compatibility.RepairedLoadCode

def seekTapeState (src : List Bool)
    (left right header work counter : List (Bool ⊕ Bool)) :
    ∀ k : Stack, List (Symbol k)
  | .source => src
  | .codeLeft => left
  | .codeRight => right
  | .header => header
  | .work => work
  | .workTmp => counter
  | _ => []

def seekModeCfg (src : List Bool)
    (left right header work counter : List (Bool ⊕ Bool))
    (s : Control) :
    PEqualNP.InterfaceAudit.SIMT2Compatibility.RepairedLoadCode.Cfg :=
  ⟨some .seekPc, s, seekTapeState src left right header work counter⟩

def decodeCfg (src : List Bool)
    (left right header : List (Bool ⊕ Bool)) :
    PEqualNP.InterfaceAudit.SIMT2Compatibility.RepairedLoadCode.Cfg :=
  ⟨some .decodeInstruction, initialControl,
    seekTapeState src left right header [] []⟩

theorem machine_seek_set_codeLeft (src : List Bool)
    (left left' right header work counter : List (Bool ⊕ Bool)) :
    @Function.update Stack (fun j => List (Symbol j)) machine.decidableEqK
      (seekTapeState src left right header work counter) .codeLeft left' =
      seekTapeState src left' right header work counter := by
  funext k
  cases k <;> simp [Function.update, seekTapeState]

theorem machine_seek_set_codeRight (src : List Bool)
    (left right right' header work counter : List (Bool ⊕ Bool)) :
    @Function.update Stack (fun j => List (Symbol j)) machine.decidableEqK
      (seekTapeState src left right header work counter) .codeRight right' =
      seekTapeState src left right' header work counter := by
  funext k
  cases k <;> simp [Function.update, seekTapeState]

theorem machine_seek_set_header (src : List Bool)
    (left right header header' work counter : List (Bool ⊕ Bool)) :
    @Function.update Stack (fun j => List (Symbol j)) machine.decidableEqK
      (seekTapeState src left right header work counter) .header header' =
      seekTapeState src left right header' work counter := by
  funext k
  cases k <;> simp [Function.update, seekTapeState]

theorem machine_seek_set_work (src : List Bool)
    (left right header work work' counter : List (Bool ⊕ Bool)) :
    @Function.update Stack (fun j => List (Symbol j)) machine.decidableEqK
      (seekTapeState src left right header work counter) .work work' =
      seekTapeState src left right header work' counter := by
  funext k
  cases k <;> simp [Function.update, seekTapeState]

theorem machine_seek_set_workTmp (src : List Bool)
    (left right header work counter counter' : List (Bool ⊕ Bool)) :
    @Function.update Stack (fun j => List (Symbol j)) machine.decidableEqK
      (seekTapeState src left right header work counter) .workTmp counter' =
      seekTapeState src left right header work counter' := by
  funext k
  cases k <;> simp [Function.update, seekTapeState]

theorem iter_trans_cast {a b : ℕ}
    {q q' qMid q'' :
      PEqualNP.InterfaceAudit.SIMT2Compatibility.RepairedLoadCode.Cfg}
    (h₁ : (flip bind machine.step)^[a] (some q) = some q')
    (hm : q' = qMid)
    (h₂ : (flip bind machine.step)^[b] (some qMid) = some q'') :
    (flip bind machine.step)^[b + a] (some q) = some q'' := by
  subst qMid
  exact iter_trans h₁ h₂

theorem iter_receipt_cast {a b : ℕ}
    {q q' r r' :
      PEqualNP.InterfaceAudit.SIMT2Compatibility.RepairedLoadCode.Cfg}
    (hab : a = b) (hstart : q = r) (hout : q' = r')
    (h : (flip bind machine.step)^[a] (some q) = some q') :
    (flip bind machine.step)^[b] (some r) = some r' := by
  subst b
  subst r
  subst r'
  exact h

theorem seekModeCfg_congr {src src' : List Bool}
    {left left' right right' header header' work work' counter counter' :
      List (Bool ⊕ Bool)} {s s' : Control}
    (hsrc : src = src') (hleft : left = left') (hright : right = right')
    (hheader : header = header') (hwork : work = work')
    (hcounter : counter = counter') (hs : s = s') :
    seekModeCfg src left right header work counter s =
      seekModeCfg src' left' right' header' work' counter' s' := by
  subst src'
  subst left'
  subst right'
  subst header'
  subst work'
  subst counter'
  subst s'
  rfl

theorem restore_code_bit (b : Bool) (src : List Bool)
    (left right header work counter : List (Bool ⊕ Bool)) :
    machine.step (seekModeCfg src (Sum.inl b :: left) right header work counter
      ⟨false, none, 0⟩) =
    some (seekModeCfg src left (Sum.inl b :: right) header work counter
      ⟨false, none, 0⟩) := by
  simp [machine, program, seekStep, restoringCode, branchIs, restoreCodeStep,
    seekModeCfg, readInternal, sawSome, TM2.step, TM2.stepAux]
  rw [machine_seek_set_codeLeft, machine_seek_set_codeRight]
  rfl

theorem restore_code_done (src : List Bool)
    (right header work counter : List (Bool ⊕ Bool)) :
    machine.step (seekModeCfg src [] right header work counter
      ⟨false, none, 0⟩) =
    some (seekModeCfg src [] right header work counter
      ⟨true, none, 0⟩) := by
  simp [machine, program, seekStep, restoringCode, branchIs, restoreCodeStep,
    seekModeCfg, readInternal, sawSome, TM2.step, TM2.stepAux]
  rw [machine_seek_set_codeLeft]
  rfl

theorem scan_true_plain (src : List Bool)
    (left right header work counter : List (Bool ⊕ Bool))
    (branch : Fin 8)
    (hscan : scanningHeader ⟨true, none, branch⟩ = true)
    (hpc : scanningPcField ⟨true, none, branch⟩ = false) :
    machine.step (seekModeCfg src left right (Sum.inl true :: header) work counter
      ⟨true, none, branch⟩) =
    some (seekModeCfg src left right header (Sum.inl true :: work) counter
      ⟨true, none, branch⟩) := by
  fin_cases branch <;>
    simp [machine, program, seekStep, restoringCode, scanningHeader,
      restoringHeader, seekingInstruction, branchIs, scanHeaderStep,
      seekModeCfg, seekTapeState, readInternal, sawSome, sawTrue,
      scanningPcField, TM2.step, TM2.stepAux] at hscan hpc ⊢ <;>
    rw [machine_seek_set_header, machine_seek_set_work] <;> rfl

theorem scan_true_pc (src : List Bool)
    (left right header work counter : List (Bool ⊕ Bool)) :
    machine.step (seekModeCfg src left right (Sum.inl true :: header) work counter
      ⟨true, none, 4⟩) =
    some (seekModeCfg src left right header (Sum.inl true :: work)
      (Sum.inl true :: counter) ⟨true, none, 4⟩) := by
  simp [machine, program, seekStep, restoringCode, scanningHeader,
    restoringHeader, seekingInstruction, branchIs, scanHeaderStep,
    seekModeCfg, readInternal, sawSome, sawTrue, scanningPcField,
    TM2.step, TM2.stepAux]
  rw [machine_seek_set_header, machine_seek_set_work, machine_seek_set_workTmp]
  rfl

theorem scan_false_plain (src : List Bool)
    (left right header work counter : List (Bool ⊕ Bool))
    (branch : Fin 8)
    (hscan : scanningHeader ⟨true, none, branch⟩ = true)
    (hpc : scanningPcField ⟨true, none, branch⟩ = false) :
    machine.step (seekModeCfg src left right (Sum.inl false :: header) work counter
      ⟨true, none, branch⟩) =
    some (seekModeCfg src left right header (Sum.inl false :: work) counter
      ⟨true, none, advanceBranch branch⟩) := by
  fin_cases branch <;>
    simp [machine, program, seekStep, restoringCode, scanningHeader,
      restoringHeader, seekingInstruction, branchIs, scanHeaderStep,
      seekModeCfg, seekTapeState, readInternal, sawSome, sawTrue,
      scanningPcField, advanceSeekHeader, advanceBranch,
      TM2.step, TM2.stepAux] at hscan hpc ⊢ <;>
    rw [machine_seek_set_header, machine_seek_set_work] <;> rfl

theorem scan_false_pc (src : List Bool)
    (left right header work : List (Bool ⊕ Bool))
    (counter : List (Bool ⊕ Bool)) :
    machine.step (seekModeCfg src left right (Sum.inl false :: header) work
      (Sum.inl true :: counter) ⟨true, none, 4⟩) =
    some (seekModeCfg src left right header (Sum.inl false :: work) counter
      ⟨true, none, 5⟩) := by
  simp [machine, program, seekStep, restoringCode, scanningHeader,
    restoringHeader, seekingInstruction, branchIs, scanHeaderStep,
    seekModeCfg, readInternal, sawSome, sawTrue, scanningPcField,
    advanceSeekHeader, advanceBranch, TM2.step, TM2.stepAux]
  rw [machine_seek_set_header, machine_seek_set_work]
  simp [seekTapeState]
  rw [machine_seek_set_workTmp]
  rfl

theorem scan_header_done (src : List Bool)
    (left right work counter : List (Bool ⊕ Bool)) :
    machine.step (seekModeCfg src left right [] work counter
      ⟨true, none, 5⟩) =
    some (seekModeCfg src left right [] work counter
      ⟨false, none, 6⟩) := by
  simp [machine, program, seekStep, restoringCode, scanningHeader,
    restoringHeader, seekingInstruction, branchIs, scanHeaderStep,
    seekModeCfg, readInternal, sawSome, lastReversedHeaderField,
    TM2.step, TM2.stepAux]
  rw [machine_seek_set_header]
  rfl

theorem restore_header_bit (b : Bool) (src : List Bool)
    (left right header work counter : List (Bool ⊕ Bool)) :
    machine.step (seekModeCfg src left right header (Sum.inl b :: work) counter
      ⟨false, none, 6⟩) =
    some (seekModeCfg src left right (Sum.inl b :: header) work counter
      ⟨false, none, 6⟩) := by
  simp [machine, program, seekStep, restoringCode, scanningHeader,
    restoringHeader, seekingInstruction, branchIs, restoreHeaderStep,
    seekModeCfg, readInternal, sawSome, TM2.step, TM2.stepAux]
  rw [machine_seek_set_work, machine_seek_set_header]
  rfl

theorem restore_header_done (src : List Bool)
    (left right header counter : List (Bool ⊕ Bool)) :
    machine.step (seekModeCfg src left right header [] counter
      ⟨false, none, 6⟩) =
    some (seekModeCfg src left right header [] counter
      ⟨false, none, 7⟩) := by
  simp [machine, program, seekStep, restoringCode, scanningHeader,
    restoringHeader, seekingInstruction, branchIs, restoreHeaderStep,
    seekModeCfg, readInternal, sawSome, TM2.step, TM2.stepAux]
  rw [machine_seek_set_work]
  rfl

theorem instruction_begin_more (src : List Bool)
    (left right header : List (Bool ⊕ Bool))
    (counter : List (Bool ⊕ Bool)) :
    machine.step (seekModeCfg src left right header []
      (Sum.inl true :: counter) ⟨false, none, 7⟩) =
    some (seekModeCfg src left right header [] counter
      ⟨false, some false, 7⟩) := by
  simp [machine, program, seekStep, restoringCode, scanningHeader,
    restoringHeader, seekingInstruction, branchIs, seekInstructionStep,
    atInstructionStart, beginInstructionScan, seekModeCfg,
    TM2.step, TM2.stepAux]
  rw [machine_seek_set_workTmp]
  rfl

theorem instruction_begin_done (src : List Bool)
    (left right header : List (Bool ⊕ Bool)) :
    machine.step (seekModeCfg src left right header [] []
      ⟨false, none, 7⟩) =
    some (decodeCfg src left right header) := by
  simp [machine, program, seekStep, restoringCode, scanningHeader,
    restoringHeader, seekingInstruction, branchIs, seekInstructionStep,
    atInstructionStart, beginInstructionScan, seekModeCfg, decodeCfg,
    TM2.step, TM2.stepAux, initialControl]
  rw [machine_seek_set_workTmp]
  rfl

theorem instruction_true (src : List Bool)
    (left right header counter : List (Bool ⊕ Bool)) (flag prior : Bool) :
    machine.step (seekModeCfg src left (Sum.inl true :: right) header [] counter
      ⟨flag, some prior, 7⟩) =
    some (seekModeCfg src (Sum.inl true :: left) right header [] counter
      ⟨false, some true, 7⟩) := by
  cases flag <;> cases prior <;>
    simp [machine, program, seekStep, restoringCode, scanningHeader,
      restoringHeader, seekingInstruction, branchIs, seekInstructionStep,
      atInstructionStart, scanInstructionBody, seekModeCfg, readInternal,
      sawSome, sawTrue, TM2.step, TM2.stepAux] <;>
    rw [machine_seek_set_codeRight, machine_seek_set_codeLeft] <;> rfl

theorem instruction_false_first (src : List Bool)
    (left right header counter : List (Bool ⊕ Bool)) :
    machine.step (seekModeCfg src left (Sum.inl false :: right) header [] counter
      ⟨false, some true, 7⟩) =
    some (seekModeCfg src (Sum.inl false :: left) right header [] counter
      ⟨true, some false, 7⟩) := by
  simp [machine, program, seekStep, restoringCode, scanningHeader,
    restoringHeader, seekingInstruction, branchIs, seekInstructionStep,
    atInstructionStart, scanInstructionBody, seekModeCfg, readInternal,
    sawSome, sawTrue, TM2.step, TM2.stepAux]
  rw [machine_seek_set_codeRight, machine_seek_set_codeLeft]
  rfl

theorem instruction_false_second (src : List Bool)
    (left right header counter : List (Bool ⊕ Bool)) :
    machine.step (seekModeCfg src left (Sum.inl false :: right) header [] counter
      ⟨true, some false, 7⟩) =
    some (seekModeCfg src (Sum.inl false :: left) right header [] counter
      ⟨false, none, 7⟩) := by
  simp [machine, program, seekStep, restoringCode, scanningHeader,
    restoringHeader, seekingInstruction, branchIs, seekInstructionStep,
    atInstructionStart, scanInstructionBody, seekModeCfg, readInternal,
    sawSome, sawTrue, TM2.step, TM2.stepAux]
  rw [machine_seek_set_codeRight, machine_seek_set_codeLeft]
  rfl

theorem instruction_eof (src : List Bool)
    (left header counter : List (Bool ⊕ Bool)) (flag : Bool) :
    machine.step (seekModeCfg src left [] header [] counter
      ⟨flag, some false, 7⟩) =
    some (seekModeCfg src left [] header [] counter
      ⟨false, none, 7⟩) := by
  cases flag <;>
    simp [machine, program, seekStep, restoringCode, scanningHeader,
      restoringHeader, seekingInstruction, branchIs, seekInstructionStep,
      atInstructionStart, scanInstructionBody, seekModeCfg, readInternal,
      sawSome, TM2.step, TM2.stepAux] <;>
    rw [machine_seek_set_codeRight] <;> rfl

/-! ## Exact finite loops -/

/-- Restore a code stack stated in its actual pop order. -/
theorem restore_code_pop_loop (popBits : List Bool) (src : List Bool)
    (right header work counter : List (Bool ⊕ Bool)) :
    (flip bind machine.step)^[popBits.length + 1]
      (some (seekModeCfg src (tagBits popBits) right header work counter
        ⟨false, none, 0⟩)) =
    some (seekModeCfg src [] ((tagBits popBits).reverse ++ right)
      header work counter ⟨true, none, 0⟩) := by
  induction popBits generalizing right with
  | nil =>
      change machine.step (seekModeCfg src [] right header work counter
        ⟨false, none, 0⟩) = _
      exact restore_code_done src right header work counter
  | cons b bits ih =>
      rw [List.length_cons, Nat.succ_add, Function.iterate_succ_apply]
      change (flip bind machine.step)^[bits.length + 1]
        (machine.step (seekModeCfg src (Sum.inl b :: tagBits bits)
          right header work counter ⟨false, none, 0⟩)) = _
      rw [restore_code_bit]
      rw [ih (Sum.inl b :: right)]
      simp [tagBits, List.reverse_cons, List.append_assoc]

theorem restore_code_loop (bits : List Bool) (src : List Bool)
    (right header work counter : List (Bool ⊕ Bool)) :
    (flip bind machine.step)^[bits.length + 1]
      (some (seekModeCfg src (tagBits bits).reverse right header work counter
        ⟨false, none, 0⟩)) =
    some (seekModeCfg src [] (tagBits bits ++ right) header work counter
      ⟨true, none, 0⟩) := by
  simpa [tagBits] using
    restore_code_pop_loop bits.reverse src right header work counter

/-- Restore the header work stack stated in its actual pop order. -/
theorem restore_header_pop_loop (popBits : List Bool) (src : List Bool)
    (left right header counter : List (Bool ⊕ Bool)) :
    (flip bind machine.step)^[popBits.length + 1]
      (some (seekModeCfg src left right header (tagBits popBits) counter
        ⟨false, none, 6⟩)) =
    some (seekModeCfg src left right ((tagBits popBits).reverse ++ header)
      [] counter ⟨false, none, 7⟩) := by
  induction popBits generalizing header with
  | nil =>
      change machine.step (seekModeCfg src left right header [] counter
        ⟨false, none, 6⟩) = _
      exact restore_header_done src left right header counter
  | cons b bits ih =>
      rw [List.length_cons, Nat.succ_add, Function.iterate_succ_apply]
      change (flip bind machine.step)^[bits.length + 1]
        (machine.step (seekModeCfg src left right header
          (Sum.inl b :: tagBits bits) counter ⟨false, none, 6⟩)) = _
      rw [restore_header_bit]
      rw [ih (Sum.inl b :: header)]
      simp [tagBits, List.reverse_cons, List.append_assoc]

theorem restore_header_loop (bits : List Bool) (src : List Bool)
    (left right header counter : List (Bool ⊕ Bool)) :
    (flip bind machine.step)^[bits.length + 1]
      (some (seekModeCfg src left right header (tagBits bits).reverse counter
        ⟨false, none, 6⟩)) =
    some (seekModeCfg src left right (tagBits bits ++ header) [] counter
      ⟨false, none, 7⟩) := by
  simpa [tagBits] using
    restore_header_pop_loop bits.reverse src left right header counter

theorem scan_plain_true_loop (n : Nat) (src : List Bool)
    (left right rest work counter : List (Bool ⊕ Bool))
    (branch : Fin 8)
    (hscan : scanningHeader ⟨true, none, branch⟩ = true)
    (hpc : scanningPcField ⟨true, none, branch⟩ = false) :
    (flip bind machine.step)^[n]
      (some (seekModeCfg src left right
        (List.replicate n (Sum.inl true) ++ rest) work counter
        ⟨true, none, branch⟩)) =
    some (seekModeCfg src left right rest
      (List.replicate n (Sum.inl true) ++ work) counter
      ⟨true, none, branch⟩) := by
  induction n generalizing work with
  | zero => rfl
  | succ n ih =>
      rw [List.replicate_succ, List.cons_append,
        Function.iterate_succ_apply]
      change (flip bind machine.step)^[n]
        (machine.step (seekModeCfg src left right
          (Sum.inl true :: (List.replicate n (Sum.inl true) ++ rest))
          work counter ⟨true, none, branch⟩)) = _
      rw [scan_true_plain _ _ _ _ _ _ _ hscan hpc]
      rw [ih (Sum.inl true :: work)]
      apply congrArg some
      exact seekModeCfg_congr rfl rfl rfl rfl
        (replicate_append_same n (Sum.inl true : Bool ⊕ Bool) work) rfl rfl

theorem scan_pc_true_loop (n : Nat) (src : List Bool)
    (left right rest work counter : List (Bool ⊕ Bool)) :
    (flip bind machine.step)^[n]
      (some (seekModeCfg src left right
        (List.replicate n (Sum.inl true) ++ rest) work counter
        ⟨true, none, 4⟩)) =
    some (seekModeCfg src left right rest
      (List.replicate n (Sum.inl true) ++ work)
      (List.replicate n (Sum.inl true) ++ counter)
      ⟨true, none, 4⟩) := by
  induction n generalizing work counter with
  | zero => rfl
  | succ n ih =>
      rw [List.replicate_succ, List.cons_append,
        Function.iterate_succ_apply]
      change (flip bind machine.step)^[n]
        (machine.step (seekModeCfg src left right
          (Sum.inl true :: (List.replicate n (Sum.inl true) ++ rest))
          work counter ⟨true, none, 4⟩)) = _
      rw [scan_true_pc]
      rw [ih (Sum.inl true :: work) (Sum.inl true :: counter)]
      apply congrArg some
      exact seekModeCfg_congr rfl rfl rfl rfl
        (replicate_append_same n (Sum.inl true : Bool ⊕ Bool) work)
        (replicate_append_same n (Sum.inl true : Bool ⊕ Bool) counter) rfl

theorem scan_plain_field (n : Nat) (src : List Bool)
    (left right header work counter : List (Bool ⊕ Bool))
    (branch : Fin 8)
    (hscan : scanningHeader ⟨true, none, branch⟩ = true)
    (hpc : scanningPcField ⟨true, none, branch⟩ = false) :
    (flip bind machine.step)^[(encN n).length]
      (some (seekModeCfg src left right
        (tagBits (encN n) ++ header) work counter
        ⟨true, none, branch⟩)) =
    some (seekModeCfg src left right header
      (tagBits (encN n).reverse ++ work) counter
      ⟨true, none, advanceBranch branch⟩) := by
  rw [show (encN n).length = n + 2 by simp [encN, un]]
  rw [show tagBits (encN n) =
      List.replicate (n + 1) (Sum.inl true) ++ [Sum.inl false] by
        simp [tagBits, encN, un]]
  rw [show (List.replicate (n + 1) (Sum.inl true) ++ [Sum.inl false]) ++ header =
      List.replicate (n + 1) (Sum.inl true) ++ (Sum.inl false :: header) by
        simp [List.append_assoc]]
  have htrue := scan_plain_true_loop (n + 1) src left right
    (Sum.inl false :: header) work counter branch hscan hpc
  have hfalse := scan_false_plain src left right header
    (List.replicate (n + 1) (Sum.inl true) ++ work) counter branch hscan hpc
  rw [show n + 2 = 1 + (n + 1) by omega]
  have hfalse' : (flip bind machine.step)^[1]
      (some (seekModeCfg src left right (Sum.inl false :: header)
        (List.replicate (n + 1) (Sum.inl true) ++ work) counter
        ⟨true, none, branch⟩)) =
      some (seekModeCfg src left right header
        (Sum.inl false :: (List.replicate (n + 1) (Sum.inl true) ++ work))
        counter ⟨true, none, advanceBranch branch⟩) := by
    change machine.step (seekModeCfg src left right (Sum.inl false :: header)
      (List.replicate (n + 1) (Sum.inl true) ++ work) counter
      ⟨true, none, branch⟩) = _
    exact hfalse
  rw [iter_trans htrue hfalse']
  simp [tagBits, encN, un, List.reverse_append, List.append_assoc,
    List.cons_append]

theorem scan_pc_field (n : Nat) (src : List Bool)
    (left right header work counter : List (Bool ⊕ Bool)) :
    (flip bind machine.step)^[(encN n).length]
      (some (seekModeCfg src left right
        (tagBits (encN n) ++ header) work counter
        ⟨true, none, 4⟩)) =
    some (seekModeCfg src left right header
      (tagBits (encN n).reverse ++ work)
      (List.replicate n (Sum.inl true) ++ counter)
      ⟨true, none, 5⟩) := by
  rw [show (encN n).length = n + 2 by simp [encN, un]]
  rw [show tagBits (encN n) =
      List.replicate (n + 1) (Sum.inl true) ++ [Sum.inl false] by
        simp [tagBits, encN, un]]
  rw [show (List.replicate (n + 1) (Sum.inl true) ++ [Sum.inl false]) ++ header =
      List.replicate (n + 1) (Sum.inl true) ++ (Sum.inl false :: header) by
        simp [List.append_assoc]]
  have htrue := scan_pc_true_loop (n + 1) src left right
    (Sum.inl false :: header) work counter
  rw [show n + 2 = 1 + (n + 1) by omega]
  have hfalse := scan_false_pc src left right header
    (List.replicate (n + 1) (Sum.inl true) ++ work)
    (List.replicate n (Sum.inl true) ++ counter)
  have hfalse' : (flip bind machine.step)^[1]
      (some (seekModeCfg src left right (Sum.inl false :: header)
        (List.replicate (n + 1) (Sum.inl true) ++ work)
        (List.replicate (n + 1) (Sum.inl true) ++ counter)
        ⟨true, none, 4⟩)) =
      some (seekModeCfg src left right header
        (Sum.inl false :: (List.replicate (n + 1) (Sum.inl true) ++ work))
        (List.replicate n (Sum.inl true) ++ counter)
        ⟨true, none, 5⟩) := by
    change machine.step (seekModeCfg src left right (Sum.inl false :: header)
      (List.replicate (n + 1) (Sum.inl true) ++ work)
      (List.replicate (n + 1) (Sum.inl true) ++ counter)
      ⟨true, none, 4⟩) = _
    rw [show List.replicate (n + 1) (Sum.inl true) =
      Sum.inl true :: List.replicate n (Sum.inl true) by
        simp [List.replicate_succ]]
    exact hfalse
  rw [iter_trans htrue hfalse']
  simp [tagBits, encN, un, List.reverse_append, List.append_assoc,
    List.cons_append]

def reversedHeaderTail (c : Code) : List (Bool ⊕ Bool) :=
  tagBits (encN c.kout) ++
  tagBits (encN c.kin) ++
  tagBits (encN c.state₀) ++
  tagBits (encN c.pc₀) ++
  List.replicate (c.nstk + 1) (Sum.inl true)

theorem reversed_header_shape (c : Code) :
    (tagBits (headerBits c)).reverse =
      Sum.inl false :: reversedHeaderTail c := by
  simp [reversedHeaderTail, headerBits, tagBits, encNs, encN, un,
    List.reverse_append, List.append_assoc]

def headerWork0 : List (Bool ⊕ Bool) := [Sum.inl false]
def headerWork1 (c : Code) := (tagBits (encN c.kout)).reverse ++ headerWork0
def headerWork2 (c : Code) := (tagBits (encN c.kin)).reverse ++ headerWork1 c
def headerWork3 (c : Code) := (tagBits (encN c.state₀)).reverse ++ headerWork2 c
def headerWork4 (c : Code) := (tagBits (encN c.pc₀)).reverse ++ headerWork3 c

theorem advanceBranch_one : advanceBranch (1 : Fin 8) = 2 := by decide
theorem advanceBranch_two : advanceBranch (2 : Fin 8) = 3 := by decide
theorem advanceBranch_three : advanceBranch (3 : Fin 8) = 4 := by decide

theorem completed_header_work (c : Code) :
    List.replicate (c.nstk + 1) (Sum.inl true) ++ headerWork4 c =
      tagBits (headerBits c) := by
  simp [headerWork4, headerWork3, headerWork2, headerWork1, headerWork0,
    headerBits, tagBits, encNs, encN, un, List.reverse_append,
    List.append_assoc]

theorem scan_header_explicit (c : Code) (src : List Bool)
    (left right : List (Bool ⊕ Bool)) :
    (flip bind machine.step)^[1 + ((c.nstk + 1) +
        ((encN c.pc₀).length + ((encN c.state₀).length +
          ((encN c.kin).length + ((encN c.kout).length + 1)))))]
      (some (seekModeCfg src left right
        (Sum.inl false ::
          (tagBits (encN c.kout) ++
            (tagBits (encN c.kin) ++
              (tagBits (encN c.state₀) ++
                (tagBits (encN c.pc₀) ++
                  List.replicate (c.nstk + 1) (Sum.inl true))))))
        [] [] ⟨true, none, 0⟩)) =
    some (seekModeCfg src left right [] (tagBits (headerBits c))
      (List.replicate c.pc₀ (Sum.inl true)) ⟨false, none, 6⟩) := by
  have h0 := scan_false_plain src left right (reversedHeaderTail c) [] []
    (0 : Fin 8) (by decide) (by decide)
  have h1 := scan_plain_field c.kout src left right
    (tagBits (encN c.kin) ++ tagBits (encN c.state₀) ++
      tagBits (encN c.pc₀) ++ List.replicate (c.nstk + 1) (Sum.inl true))
    headerWork0 [] (1 : Fin 8) (by decide) (by decide)
  have h2 := scan_plain_field c.kin src left right
    (tagBits (encN c.state₀) ++ tagBits (encN c.pc₀) ++
      List.replicate (c.nstk + 1) (Sum.inl true))
    (headerWork1 c) [] (2 : Fin 8) (by decide) (by decide)
  have h3 := scan_plain_field c.state₀ src left right
    (tagBits (encN c.pc₀) ++ List.replicate (c.nstk + 1) (Sum.inl true))
    (headerWork2 c) [] (3 : Fin 8) (by decide) (by decide)
  have h4 := scan_pc_field c.pc₀ src left right
    (List.replicate (c.nstk + 1) (Sum.inl true)) (headerWork3 c) []
  have h5 := scan_plain_true_loop (c.nstk + 1) src left right []
    (headerWork4 c) (List.replicate c.pc₀ (Sum.inl true))
    (5 : Fin 8) (by decide) (by decide)
  have h6 := scan_header_done src left right (tagBits (headerBits c))
    (List.replicate c.pc₀ (Sum.inl true))
  have h0' : (flip bind machine.step)^[1]
      (some (seekModeCfg src left right
        (Sum.inl false :: reversedHeaderTail c) [] []
        ⟨true, none, 0⟩)) =
      some (seekModeCfg src left right (reversedHeaderTail c)
        headerWork0 [] ⟨true, none, 1⟩) := by
    change machine.step (seekModeCfg src left right
      (Sum.inl false :: reversedHeaderTail c) [] []
      ⟨true, none, 0⟩) = _
    simpa [advanceBranch, headerWork0] using h0
  have h6' : (flip bind machine.step)^[1]
      (some (seekModeCfg src left right [] (tagBits (headerBits c))
        (List.replicate c.pc₀ (Sum.inl true)) ⟨true, none, 5⟩)) =
      some (seekModeCfg src left right [] (tagBits (headerBits c))
        (List.replicate c.pc₀ (Sum.inl true)) ⟨false, none, 6⟩) := by
    change machine.step (seekModeCfg src left right [] (tagBits (headerBits c))
      (List.replicate c.pc₀ (Sum.inl true)) ⟨true, none, 5⟩) = _
    exact h6
  simp only [reversedHeaderTail, List.append_assoc] at h0'
  have h1' := h1
  rw [advanceBranch_one] at h1'
  simp only [List.append_assoc, headerWork1, headerWork0] at h1'
  have h2' := h2
  rw [advanceBranch_two] at h2'
  simp only [List.append_assoc, headerWork2, headerWork1, headerWork0,
    ] at h2'
  have h3' := h3
  rw [advanceBranch_three] at h3'
  simp only [List.append_assoc, headerWork3, headerWork2, headerWork1,
    headerWork0] at h3'
  have h4' := h4
  have h5' := h5
  rw [completed_header_work] at h5'
  simp only [headerWork4, headerWork3, headerWork2, headerWork1,
    headerWork0, advanceBranch] at h4' h5'
  have h01 := iter_trans h0' h1'
  have h2'' : (flip bind machine.step)^[(encN c.kin).length]
      (some (seekModeCfg src left right
        (tagBits (encN c.kin) ++
          (tagBits (encN c.state₀) ++
            (tagBits (encN c.pc₀) ++ List.replicate (c.nstk + 1) (Sum.inl true))))
        (tagBits (encN c.kout).reverse ++ [Sum.inl false]) []
        ⟨true, none, 2⟩)) =
      some (seekModeCfg src left right
        (tagBits (encN c.state₀) ++
          (tagBits (encN c.pc₀) ++ List.replicate (c.nstk + 1) (Sum.inl true)))
        (tagBits (encN c.kin).reverse ++
          (tagBits (encN c.kout).reverse ++ [Sum.inl false])) []
        ⟨true, none, 3⟩) := by
    convert h2' using 1
    all_goals try { exact Subsingleton.elim _ _ }
    all_goals simp only [tagBits, List.map_reverse]
  have h012 := iter_trans h01 h2''
  have hm23 :
      (seekModeCfg src left right
        (tagBits (encN c.state₀) ++
          (tagBits (encN c.pc₀) ++ List.replicate (c.nstk + 1) (Sum.inl true)))
        (tagBits (encN c.kin).reverse ++
          (tagBits (encN c.kout).reverse ++ [Sum.inl false])) []
        ⟨true, none, 3⟩) =
      (seekModeCfg src left right
        (tagBits (encN c.state₀) ++
          (tagBits (encN c.pc₀) ++ List.replicate (c.nstk + 1) (Sum.inl true)))
        ((tagBits (encN c.kin)).reverse ++
          ((tagBits (encN c.kout)).reverse ++ [Sum.inl false])) []
        ⟨true, none, 3⟩) := by
    exact seekModeCfg_congr rfl rfl rfl rfl
      (by simp only [tagBits, List.map_reverse]) rfl rfl
  have h0123 := iter_trans_cast h012 hm23 h3'
  have hm34 :
      (seekModeCfg src left right
        (tagBits (encN c.pc₀) ++ List.replicate (c.nstk + 1) (Sum.inl true))
        (tagBits (encN c.state₀).reverse ++
          ((tagBits (encN c.kin)).reverse ++
            ((tagBits (encN c.kout)).reverse ++ [Sum.inl false]))) []
        ⟨true, none, 4⟩) =
      (seekModeCfg src left right
        (tagBits (encN c.pc₀) ++ List.replicate (c.nstk + 1) (Sum.inl true))
        ((tagBits (encN c.state₀)).reverse ++
          ((tagBits (encN c.kin)).reverse ++
            ((tagBits (encN c.kout)).reverse ++ [Sum.inl false]))) []
        ⟨true, none, 4⟩) := by
    exact seekModeCfg_congr rfl rfl rfl rfl
      (by simp only [tagBits, List.map_reverse]) rfl rfl
  have h01234 := iter_trans_cast h0123 hm34 h4'
  have hm45 :
      (seekModeCfg src left right
        (List.replicate (c.nstk + 1) (Sum.inl true))
        (tagBits (encN c.pc₀).reverse ++
          ((tagBits (encN c.state₀)).reverse ++
            ((tagBits (encN c.kin)).reverse ++
              ((tagBits (encN c.kout)).reverse ++ [Sum.inl false]))))
        (List.replicate c.pc₀ (Sum.inl true) ++ [])
        ⟨true, none, 5⟩) =
      (seekModeCfg src left right
        (List.replicate (c.nstk + 1) (Sum.inl true) ++ [])
        ((tagBits (encN c.pc₀)).reverse ++
          ((tagBits (encN c.state₀)).reverse ++
            ((tagBits (encN c.kin)).reverse ++
              ((tagBits (encN c.kout)).reverse ++ [Sum.inl false]))))
        (List.replicate c.pc₀ (Sum.inl true))
        ⟨true, none, 5⟩) := by
    exact seekModeCfg_congr rfl rfl rfl
      (by simp only [List.append_nil])
      (by simp only [tagBits, List.map_reverse])
      (by simp only [List.append_nil]) rfl
  have h012345 := iter_trans_cast h01234 hm45 h5'
  have hall := iter_trans h012345 h6'
  exact hall

theorem scan_header_concrete (c : Code) (src : List Bool)
    (left right : List (Bool ⊕ Bool)) :
    (flip bind machine.step)^[(headerBits c).length + 1]
      (some (seekModeCfg src left right (tagBits (headerBits c)).reverse [] []
        ⟨true, none, 0⟩)) =
    some (seekModeCfg src left right [] (tagBits (headerBits c))
      (List.replicate c.pc₀ (Sum.inl true)) ⟨false, none, 6⟩) := by
  have hcost : (headerBits c).length + 1 =
      1 + ((c.nstk + 1) +
        ((encN c.pc₀).length + ((encN c.state₀).length +
          ((encN c.kin).length + ((encN c.kout).length + 1))))) := by
    simp [headerBits, encNs, encN, un]
    omega
  rw [hcost, reversed_header_shape]
  have hstart :
      seekModeCfg src left right (Sum.inl false :: reversedHeaderTail c) [] []
        ⟨true, none, 0⟩ =
      seekModeCfg src left right
        (Sum.inl false ::
          (tagBits (encN c.kout) ++
            (tagBits (encN c.kin) ++
              (tagBits (encN c.state₀) ++
                (tagBits (encN c.pc₀) ++
                  List.replicate (c.nstk + 1) (Sum.inl true))))))
        [] [] ⟨true, none, 0⟩ := by
    exact seekModeCfg_congr rfl rfl rfl
      (by simp only [reversedHeaderTail, List.append_assoc]) rfl rfl rfl
  rw [hstart]
  exact scan_header_explicit c src left right

/-! ## Moving complete encoded instructions across the zipper -/

theorem instruction_true_loop (n : Nat) (src : List Bool)
    (left rest header counter : List (Bool ⊕ Bool)) (flag prior : Bool) :
    (flip bind machine.step)^[n]
      (some (seekModeCfg src left
        (List.replicate n (Sum.inl true) ++ rest) header [] counter
        ⟨flag, some prior, 7⟩)) =
    some (seekModeCfg src
      (List.replicate n (Sum.inl true) ++ left) rest header [] counter
      ⟨if n = 0 then flag else false, some (if n = 0 then prior else true), 7⟩) := by
  induction n generalizing left flag prior with
  | zero =>
      cases flag <;> cases prior <;> rfl
  | succ n ih =>
      rw [List.replicate_succ, List.cons_append,
        Function.iterate_succ_apply]
      change (flip bind machine.step)^[n]
        (machine.step (seekModeCfg src left
          (Sum.inl true :: (List.replicate n (Sum.inl true) ++ rest))
          header [] counter ⟨flag, some false, 7⟩)) = _
      rw [instruction_true]
      rw [ih (Sum.inl true :: left) false true]
      apply congrArg some
      exact seekModeCfg_congr rfl
        (replicate_append_same n (Sum.inl true : Bool ⊕ Bool) left)
        rfl rfl rfl rfl (by simp)

theorem instruction_number (n : Nat) (src : List Bool)
    (left rest header counter : List (Bool ⊕ Bool)) (flag : Bool) :
    (flip bind machine.step)^[(encN n).length]
      (some (seekModeCfg src left (tagBits (encN n) ++ rest)
        header [] counter ⟨flag, some false, 7⟩)) =
    some (seekModeCfg src (tagBits (encN n).reverse ++ left) rest
      header [] counter ⟨true, some false, 7⟩) := by
  rw [show (encN n).length = n + 2 by simp [encN, un]]
  rw [show tagBits (encN n) =
      List.replicate (n + 1) (Sum.inl true) ++ [Sum.inl false] by
        simp [tagBits, encN, un]]
  have ht := instruction_true_loop (n + 1) src left
    (Sum.inl false :: rest) header counter flag false
  have hf := instruction_false_first src
    (List.replicate (n + 1) (Sum.inl true) ++ left) rest header counter
  have hf' : (flip bind machine.step)^[1]
      (some (seekModeCfg src
        (List.replicate (n + 1) (Sum.inl true) ++ left)
        (Sum.inl false :: rest) header [] counter
        ⟨false, some true, 7⟩)) =
      some (seekModeCfg src
        (Sum.inl false :: (List.replicate (n + 1) (Sum.inl true) ++ left))
        rest header [] counter ⟨true, some false, 7⟩) := by
    change machine.step (seekModeCfg src
      (List.replicate (n + 1) (Sum.inl true) ++ left)
      (Sum.inl false :: rest) header [] counter
      ⟨false, some true, 7⟩) = _
    exact hf
  rw [show n + 2 = 1 + (n + 1) by omega]
  rw [show List.replicate (n + 1) (Sum.inl true) ++ [Sum.inl false] ++ rest =
      List.replicate (n + 1) (Sum.inl true) ++ (Sum.inl false :: rest) by
        simp [List.append_assoc]]
  rw [iter_trans ht hf']
  simp [tagBits, encN, un, List.reverse_append, List.cons_append,
    List.append_assoc]

theorem instruction_numbers (fields : List ℕ) (src : List Bool)
    (left rest header counter : List (Bool ⊕ Bool)) (flag : Bool) :
    (flip bind machine.step)^[(encNs fields).length]
      (some (seekModeCfg src left (tagBits (encNs fields) ++ rest)
        header [] counter ⟨flag, some false, 7⟩)) =
    some (seekModeCfg src (tagBits (encNs fields).reverse ++ left) rest
      header [] counter ⟨if fields = [] then flag else true, some false, 7⟩) := by
  induction fields generalizing left flag with
  | nil =>
      cases flag <;> rfl
  | cons n fields ih =>
      rw [encNs_cons, tagBits, List.map_append, List.length_append]
      have hn := instruction_number n src left
        (tagBits (encNs fields) ++ rest) header counter flag
      have hr := ih (tagBits (encN n).reverse ++ left) true
      have hall := iter_trans hn hr
      simp only [tagBits] at hall
      rw [show (encN n).length + (encNs fields).length =
        (encNs fields).length + (encN n).length by omega]
      rw [List.append_assoc]
      rw [hall]
      simp [tagBits, List.reverse_append, List.append_assoc]

theorem instruction_complete (i : Instr) (src : List Bool)
    (left rest header counter : List (Bool ⊕ Bool)) :
    (flip bind machine.step)^[(encNs (instrNs i)).length + 1]
      (some (seekModeCfg src left
        (tagBits (encNs (instrNs i)) ++ Sum.inl false :: rest)
        header [] counter ⟨false, some false, 7⟩)) =
    some (seekModeCfg src
      (Sum.inl false :: tagBits (encNs (instrNs i)).reverse ++ left)
      rest header [] counter ⟨false, none, 7⟩) := by
  have hn := instruction_numbers (instrNs i) src left
    (Sum.inl false :: rest) header counter false
  have hnon : instrNs i ≠ [] := by
    cases i <;> simp [instrNs]
  simp only [hnon, ↓reduceIte] at hn
  have hf := instruction_false_second src
    (tagBits (encNs (instrNs i)).reverse ++ left) rest header counter
  have hf' : (flip bind machine.step)^[1]
      (some (seekModeCfg src (tagBits (encNs (instrNs i)).reverse ++ left)
        (Sum.inl false :: rest) header [] counter
        ⟨true, some false, 7⟩)) =
      some (seekModeCfg src
        (Sum.inl false :: tagBits (encNs (instrNs i)).reverse ++ left)
        rest header [] counter ⟨false, none, 7⟩) := by
    change machine.step (seekModeCfg src
      (tagBits (encNs (instrNs i)).reverse ++ left)
      (Sum.inl false :: rest) header [] counter
      ⟨true, some false, 7⟩) = _
    simpa [List.cons_append] using hf
  rw [show (encNs (instrNs i)).length + 1 =
      1 + (encNs (instrNs i)).length by omega]
  exact iter_trans hn hf'

def seekInstructionCost : Nat → List Instr → Nat
  | 0, _ => 1
  | n + 1, [] => 2 + seekInstructionCost n []
  | n + 1, i :: P =>
      1 + ((encNs (instrNs i)).length + 1) + seekInstructionCost n P

theorem encP_cons (i : Instr) (P : List Instr) :
    tagBits (encP (i :: P)) =
      tagBits (encNs (instrNs i)) ++ Sum.inl false :: tagBits (encP P) := by
  simp [encP, encLL_cons, tagBits, List.append_assoc]

theorem seek_instruction_run (pc : Nat) (P : List Instr) (src : List Bool)
    (left header : List (Bool ⊕ Bool)) :
    (flip bind machine.step)^[seekInstructionCost pc P]
      (some (seekModeCfg src left (tagBits (encP P)) header []
        (List.replicate pc (Sum.inl true)) ⟨false, none, 7⟩)) =
    some (decodeCfg src
      ((tagBits (encLL ((P.take pc).map instrNs))).reverse ++ left)
      (tagBits (encLL ((P.drop pc).map instrNs))) header) := by
  induction pc generalizing P left with
  | zero =>
      simp only [seekInstructionCost, List.replicate_zero, List.take_zero,
        List.drop_zero, List.map_nil, encLL_nil, tagBits, List.map_nil,
        List.reverse_nil, List.nil_append]
      change machine.step (seekModeCfg src left (tagBits (encP P))
        header [] [] ⟨false, none, 7⟩) = _
      rw [instruction_begin_done]
      rfl
  | succ pc ih =>
      cases P with
      | nil =>
          simp only [seekInstructionCost, encP, encLL_nil, tagBits,
            List.map_nil, List.replicate_succ, List.take_nil, List.drop_nil,
            List.reverse_nil, List.nil_append]
          change (flip bind machine.step)^[2 + seekInstructionCost pc []]
            (some (seekModeCfg src left [] header []
              (Sum.inl true :: List.replicate pc (Sum.inl true))
              ⟨false, none, 7⟩)) = _
          have hb := instruction_begin_more src left [] header
            (List.replicate pc (Sum.inl true))
          have he := instruction_eof src left header
            (List.replicate pc (Sum.inl true)) false
          have hbe := iter_trans
            (show (flip bind machine.step)^[1]
              (some (seekModeCfg src left [] header []
                (Sum.inl true :: List.replicate pc (Sum.inl true))
                ⟨false, none, 7⟩)) = _ by
              change machine.step (seekModeCfg src left [] header []
                (Sum.inl true :: List.replicate pc (Sum.inl true))
                ⟨false, none, 7⟩) = _
              exact hb)
            (show (flip bind machine.step)^[1]
              (some (seekModeCfg src left [] header []
                (List.replicate pc (Sum.inl true))
                ⟨false, some false, 7⟩)) = _ by
              change machine.step (seekModeCfg src left [] header []
                (List.replicate pc (Sum.inl true))
                ⟨false, some false, 7⟩) = _
              exact he)
          have hr := ih [] left
          simp only [List.take_nil, List.drop_nil, List.map_nil, encLL_nil,
            tagBits, List.reverse_nil, List.nil_append, encP] at hr
          have hall := iter_trans hbe hr
          rw [show 2 + seekInstructionCost pc [] =
            seekInstructionCost pc [] + (1 + 1) by omega]
          exact hall
      | cons i P =>
          rw [show List.replicate (pc + 1) (Sum.inl true) =
            Sum.inl true :: List.replicate pc (Sum.inl true) by
              simp [List.replicate_succ]]
          have hb := instruction_begin_more src left (tagBits (encP (i :: P)))
            header (List.replicate pc (Sum.inl true))
          have hi := instruction_complete i src left (tagBits (encP P))
            header (List.replicate pc (Sum.inl true))
          have hbi := iter_trans
            (show (flip bind machine.step)^[1]
              (some (seekModeCfg src left (tagBits (encP (i :: P)))
                header [] (Sum.inl true :: List.replicate pc (Sum.inl true))
                ⟨false, none, 7⟩)) = _ by
              change machine.step (seekModeCfg src left (tagBits (encP (i :: P)))
                header [] (Sum.inl true :: List.replicate pc (Sum.inl true))
                ⟨false, none, 7⟩) = _
              rw [hb]
              exact congrArg some (seekModeCfg_congr rfl rfl
                (encP_cons i P) rfl rfl rfl rfl))
            (show (flip bind machine.step)^[(encNs (instrNs i)).length + 1]
              (some (seekModeCfg src left
                (tagBits (encNs (instrNs i)) ++ Sum.inl false :: tagBits (encP P))
                header [] (List.replicate pc (Sum.inl true))
                ⟨false, some false, 7⟩)) = _ by simpa [encP, encLL_cons] using hi)
          have hr := ih P
            (Sum.inl false :: tagBits (encNs (instrNs i)).reverse ++ left)
          have hall := iter_trans hbi hr
          rw [show seekInstructionCost (pc + 1) (i :: P) =
            seekInstructionCost pc P + ((encNs (instrNs i)).length + 1 + 1) by
              simp [seekInstructionCost]; omega]
          simpa [encP, encLL_cons, tagBits, List.reverse_append,
            List.append_assoc] using hall

def seekPcCost (c : Code) : Nat :=
  (encP c.prog).length + 1 +
  ((headerBits c).length + 1) +
  ((headerBits c).length + 1) +
  seekInstructionCost c.pc₀ c.prog

theorem seekPc_run_explicit (c : Code) (x : List Bool) :
    (flip bind machine.step)^[seekInstructionCost c.pc₀ c.prog +
      ((headerBits c).length + 1 +
        ((headerBits c).length + 1 + ((encP c.prog).length + 1)))]
      (some (seekModeCfg x ((tagBits (encP c.prog)).reverse) []
        (tagBits (headerBits c)).reverse [] [] ⟨false, none, 0⟩)) =
    some (decodeCfg x
      (tagBits (encLL ((c.prog.take c.pc₀).map instrNs))).reverse
      (tagBits (encLL ((c.prog.drop c.pc₀).map instrNs)))
      (tagBits (headerBits c)).reverse) := by
  have hcode := restore_code_loop (encP c.prog) x []
    (tagBits (headerBits c)).reverse [] []
  have hheader := scan_header_concrete c x [] (tagBits (encP c.prog))
  have hrestore := restore_header_pop_loop (headerBits c) x []
    (tagBits (encP c.prog)) [] (List.replicate c.pc₀ (Sum.inl true))
  have hseek := seek_instruction_run c.pc₀ c.prog x []
    (tagBits (headerBits c)).reverse
  have hcode' := hcode
  simp only [List.append_nil] at hcode'
  have h01 := iter_trans hcode' hheader
  have hrestore' := hrestore
  simp only [List.append_nil] at hrestore'
  have hseek' := hseek
  simp only [List.append_nil] at hseek'
  have h012 := iter_trans h01 hrestore'
  have hall := iter_trans h012 hseek'
  simpa [encP, tagBits, List.map_reverse] using hall

theorem seekPc_run (c : Code) (x : List Bool) :
    (flip bind machine.step)^[seekPcCost c]
      (some (seekCfg x ((encP c.prog).map Sum.inl).reverse
        (tagBits (headerBits c)).reverse)) =
    some (decodeCfg x
      (tagBits (encLL ((c.prog.take c.pc₀).map instrNs))).reverse
      (tagBits (encLL ((c.prog.drop c.pc₀).map instrNs)))
      (tagBits (headerBits c)).reverse) := by
  have hcost : seekPcCost c = seekInstructionCost c.pc₀ c.prog +
      ((headerBits c).length + 1 +
        ((headerBits c).length + 1 + ((encP c.prog).length + 1))) := by
    simp [seekPcCost]
    omega
  rw [hcost]
  have hstart :
      seekCfg x ((encP c.prog).map Sum.inl).reverse
        (tagBits (headerBits c)).reverse =
      seekModeCfg x (tagBits (encP c.prog)).reverse []
        (tagBits (headerBits c)).reverse [] [] ⟨false, none, 0⟩ := by
    apply congrArg (fun S =>
      (⟨some .seekPc, control 0, S⟩ :
        PEqualNP.InterfaceAudit.SIMT2Compatibility.RepairedLoadCode.Cfg))
    funext k
    cases k <;> simp [headerTapeState, tapeState, seekTapeState,
      Function.update, tagBits, List.map_reverse]
  rw [hstart]
  exact seekPc_run_explicit c x

def loadParseSeekCost (c : Code) : Nat :=
  seekPcCost c + ((headerBits c).length + (2 * (encP c.prog).length + 2))

theorem loadParseSeek_encCode (c : Code) (x : List Bool) :
    (flip bind machine.step)^[loadParseSeekCost c]
      (some (cfg (encCode c ++ x) [] [] (control 0))) =
    some (decodeCfg x
      (tagBits (encLL ((c.prog.take c.pc₀).map instrNs))).reverse
      (tagBits (encLL ((c.prog.drop c.pc₀).map instrNs)))
      (tagBits (headerBits c)).reverse) := by
  exact iter_trans (loadAndParseHeader_encCode c x) (seekPc_run c x)

end PEqualNP.InterfaceAudit.SIMT2Compatibility.RepairedSeekPc

#print axioms PEqualNP.InterfaceAudit.SIMT2Compatibility.RepairedSeekPc.scan_header_concrete
#print axioms PEqualNP.InterfaceAudit.SIMT2Compatibility.RepairedSeekPc.seek_instruction_run
#print axioms PEqualNP.InterfaceAudit.SIMT2Compatibility.RepairedSeekPc.seekPc_run
#print axioms PEqualNP.InterfaceAudit.SIMT2Compatibility.RepairedSeekPc.loadParseSeek_encCode
