import Mathlib.Computability.TuringMachine.Computable

/-!
# Repaired SIM-T2 interpreter anatomy

This local inactive scaffold fixes the finite stack, phase, alphabet and state
types for the repaired interpreter.  It is deliberately not the interpreter's
program: `anatomyProgram` halts at every phase.  A later implementation must
replace each halt with a real transition and prove the corresponding phase
invariant before this file can support a simulation claim.
-/

namespace PEqualNP.InterfaceAudit.SIMT2Compatibility.RepairedAnatomy

open Turing

/-- The repaired interpreter's finite stacks.

`unreadInput` is distinct from `generatedInput`: this is the representation
change that permits untouched raw input to be charged once rather than carried
through every encoded work-state update.
-/
inductive Stack
  | source
  | codeLeft
  | codeRight
  | header
  | work
  | workTmp
  | generatedInput
  | unreadInput
  | outputTmp
  | output
  deriving DecidableEq, Repr

instance : Fintype Stack :=
  Fintype.ofList
    [.source, .codeLeft, .codeRight, .header, .work, .workTmp,
      .generatedInput, .unreadInput, .outputTmp, .output]
    (fun k => by cases k <;> simp)

/-- The nine declared movements, plus a final resting label. -/
inductive Phase
  | loadCode
  | parseHeader
  | seekPc
  | decodeInstruction
  | lookupTable
  | executeStack
  | simulateStep
  | iterateSteps
  | cleanup
  | done
  deriving DecidableEq, Repr

instance : Fintype Phase :=
  Fintype.ofList
    [.loadCode, .parseHeader, .seekPc, .decodeInstruction, .lookupTable,
      .executeStack, .simulateStep, .iterateSteps, .cleanup, .done]
    (fun p => by cases p <;> simp)

/-- Bit symbols are enough for the external source and result. Internal stacks
use tagged bits so phase-local separators can remain explicit. -/
abbrev Symbol : Stack → Type
  | .source | .unreadInput | .output => Bool
  | _ => Bool ⊕ Bool

/-- Finite control only. Unbounded code, counters, stacks and unread input stay
on tapes rather than being smuggled into the control state. -/
structure Control where
  flag : Bool
  carried : Option Bool
  branch : Fin 8
  deriving DecidableEq, Repr

instance : Fintype Control := Fintype.ofEquiv
  (Bool × Option Bool × Fin 8)
  { toFun := fun c => ⟨c.1, c.2.1, c.2.2⟩
    invFun := fun c => (c.flag, c.carried, c.branch)
    left_inv := by intro c; rcases c with ⟨a, b, d⟩; rfl
    right_inv := by intro c; cases c; rfl }

def initialControl : Control := ⟨false, none, 0⟩

/-- Placeholder program used only to type-check the anatomy. Every phase halts;
therefore no semantic, running-time or output theorem may use this definition
as an interpreter. -/
def anatomyProgram (_ : Phase) :
    TM2.Stmt Symbol Phase Control := .halt

/-- A literal fixed `FinTM2` carrying the repaired anatomy. This is a scaffold,
not the repaired interpreter. -/
def anatomyMachine : FinTM2 where
  K := Stack
  k₀ := .source
  k₁ := .output
  Γ := Symbol
  Λ := Phase
  main := .loadCode
  σ := Control
  initialState := initialControl
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := anatomyProgram

theorem unread_ne_work : Stack.unreadInput ≠ Stack.work := by decide
theorem unread_ne_generated : Stack.unreadInput ≠ Stack.generatedInput := by decide
theorem source_ne_output : anatomyMachine.k₀ ≠ anatomyMachine.k₁ := by decide

/-- The declared control route is finite and contains every phase exactly once
before the resting label. -/
def route : List Phase :=
  [.loadCode, .parseHeader, .seekPc, .decodeInstruction, .lookupTable,
    .executeStack, .simulateStep, .iterateSteps, .cleanup, .done]

theorem route_length : route.length = 10 := by decide
theorem route_nodup : route.Nodup := by decide

end PEqualNP.InterfaceAudit.SIMT2Compatibility.RepairedAnatomy

#print axioms PEqualNP.InterfaceAudit.SIMT2Compatibility.RepairedAnatomy.route_nodup

