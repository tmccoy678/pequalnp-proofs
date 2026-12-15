import PEqualNP.InterfaceAudit.ParameterClock
import PEqualNP.MetaComplexity.Helpers.MachineReloc

/-!
# Explicit output-sensitive tabulation

With an explicit unary output clock already present, this module converts each
unary index to its exact `encodeNat` header, invokes the certified indexed
machine once, and concatenates the singleton results in increasing index order.
-/

namespace PEqualNP.InterfaceAudit.ExplicitTabulator

open PEqualNP.Library PEqualNP.Library.Machines PEqualNP.Library.Universal
open PEqualNP.InterfaceAudit.RedBitMachine
open PEqualNP.InterfaceAudit.ParameterClock

local notation "CPTs" =>
  ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)

def delimitD (_ : Unit) (b : Bool) : Unit × Option Bool × Option Bool :=
  ((), some true, some b)

def delimitFin (_ : Unit) : Option Bool := some false

theorem delimit_run (w : List Bool) :
    fstRun2 delimitD delimitFin () w = EncodeNatParser.delimited w := by
  induction w with
  | nil => rfl
  | cons b w ih => simp [fstRun2, delimitD, EncodeNatParser.delimited, ih]

theorem cpt_delimited : CPTs EncodeNatParser.delimited :=
  fst2_polyTime _ _ _ delimitD delimitFin () (fun w => (delimit_run w).symm)

theorem delimited_bits (k : ℕ) :
    EncodeNatParser.delimited k.bits = PEqualNP.CircuitLowerBounds.encodeNat k := by
  simp [EncodeNatParser.delimited, PEqualNP.CircuitLowerBounds.encodeNat]

def countField (w : List Bool) : List Bool := (unpairB w).1
def argField (w : List Bool) : List Bool := (unpairB w).2
def kArg (w : List Bool) : List Bool := (unpairB w).1
def xArg (w : List Bool) : List Bool := (unpairB w).2

def indexUnary (w : List Bool) : List Bool := (unpairB w).1
def stepArg (w : List Bool) : List Bool := (unpairB w).2

def tabQuery (w : List Bool) : List Bool :=
  EncodeNatParser.delimited (kArg (stepArg w)) ++
    PEqualNP.MetaComplexity.Helpers.MachineReloc.rlBin (indexUnary w) ++
      xArg (stepArg w)

def tabStep (w : List Bool) : List Bool := redBitMachine (tabQuery w)

def tabulateClocked (w : List Bool) : List Bool :=
  (List.range (countField w).length).flatMap fun i =>
    tabStep (pairB (un i) (argField w))

theorem tabStep_spec (k i : ℕ) (x : List Bool) :
    tabStep (pairB (un i) (pairB k.bits x)) = [Red.redBit (x, k) i] := by
  unfold tabStep tabQuery indexUnary stepArg kArg xArg
  simp only [unpairB_pairB]
  rw [
    PEqualNP.MetaComplexity.Helpers.MachineReloc.rlBin_un,
    delimited_bits]
  change redBitMachine (Red.encodeRedBitQuery ((x, k), i)) = _
  exact redBitMachine_encoded k i x

private theorem cpt_indexUnary : CPTs indexUnary := cpt_unpairB1
private theorem cpt_stepArg : CPTs stepArg := cpt_unpairB2
private theorem cpt_stepK : CPTs (fun w => kArg (stepArg w)) :=
  cpt_unpairB1_1 cpt_stepArg
private theorem cpt_stepX : CPTs (fun w => xArg (stepArg w)) :=
  cpt_unpairB2_1 cpt_stepArg

private theorem cpt_tabQuery : CPTs tabQuery :=
  PEqualNP.Library.SearchHelpers.TwoSat.cptG
    (cpt_app2
      (cpt_app2 (cpt_comp cpt_stepK cpt_delimited)
      (cpt_comp cpt_indexUnary PEqualNP.MetaComplexity.Helpers.MachineReloc.cpt_rlBin)
      ) cpt_stepX) (fun _ => rfl)

theorem cpt_tabStep : CPTs tabStep :=
  PEqualNP.Library.SearchHelpers.TwoSat.cptG
    (cpt_comp cpt_tabQuery cpt_redBitMachine) (fun _ => rfl)

private theorem cpt_countField : CPTs countField := cpt_unpairB1
private theorem cpt_argField : CPTs argField := cpt_unpairB2

theorem cpt_tabulateClocked : CPTs tabulateClocked :=
  PEqualNP.Library.SearchHelpers.TwoSat.cptG
    (PEqualNP.Library.SearchHelpers.Tab.StepW.cpt_flatMapRange
      cpt_tabStep cpt_countField cpt_argField) (fun _ => rfl)

/-- Public instance encoding: preserve the parameter header and append the
exact explicit data returned by the clocked tabulator. -/
def tabulateEncoded (w : List Bool) : List Bool :=
  EncodeNatParser.delimited (kArg (argField w)) ++ tabulateClocked w

theorem cpt_tabulateEncoded : CPTs tabulateEncoded := by
  have hk : CPTs (fun w => kArg (argField w)) :=
    cpt_unpairB1_1 cpt_argField
  exact cpt_app2 (cpt_comp hk cpt_delimited) cpt_tabulateClocked

theorem flatMap_singletons {α β : Type} (f : α → β) (l : List α) :
    l.flatMap (fun a => [f a]) = l.map f := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

theorem map_range_eq_ofFn {α : Type} (n : ℕ) (f : ℕ → α) :
    (List.range n).map f = List.ofFn (fun i : Fin n => f i.val) := by
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    simp

theorem tabulateClocked_spec (count : List Bool) (k : ℕ) (x : List Bool) :
    tabulateClocked (pairB count (pairB k.bits x)) =
      List.ofFn (fun i : Fin count.length => Red.redBit (x, k) i.val) := by
  unfold tabulateClocked countField argField
  rw [unpairB_pairB]
  have hcells : (List.range count.length).flatMap
      (fun i => tabStep (pairB (un i) (pairB k.bits x))) =
      (List.range count.length).flatMap
        (fun i => [Red.redBit (x, k) i]) := by
    apply List.flatMap_congr
    intro i hi
    exact tabStep_spec k i x
  rw [hcells, flatMap_singletons, map_range_eq_ofFn]

theorem tabulateEncoded_spec (count : List Bool) (k : ℕ) (x : List Bool) :
    tabulateEncoded (pairB count (pairB k.bits x)) =
      Red.EA (List.ofFn (fun i : Fin count.length => Red.redBit (x, k) i.val), k) := by
  unfold tabulateEncoded argField kArg
  simp only [unpairB_pairB]
  rw [delimited_bits, tabulateClocked_spec]
  rfl

def explicitData (x : List Bool) (k : ℕ) : List Bool :=
  tabulateClocked (pairB (outputClock k.bits) (pairB k.bits x))

theorem explicitData_eq_red (x : List Bool) (k : ℕ) :
    explicitData x k = (Red.red (x, k)).1 := by
  rw [explicitData, tabulateClocked_spec, outputClock_bits_length]
  simpa [pow_succ, mul_assoc] using (Red.red_data_eq_tabulate (x, k)).symm

def explicitEncoded (x : List Bool) (k : ℕ) : List Bool :=
  tabulateEncoded (pairB (outputClock k.bits) (pairB k.bits x))

theorem explicitEncoded_eq_red (x : List Bool) (k : ℕ) :
    explicitEncoded x k = Red.EA (Red.red (x, k)) := by
  rw [explicitEncoded, tabulateEncoded_spec, outputClock_bits_length]
  simp only [Red.EA, Red.red_parameter]
  congr 1
  simpa [pow_succ, mul_assoc] using (Red.red_data_eq_tabulate (x, k)).symm

end PEqualNP.InterfaceAudit.ExplicitTabulator

#print axioms PEqualNP.InterfaceAudit.ExplicitTabulator.tabulateClocked_spec
#print axioms PEqualNP.InterfaceAudit.ExplicitTabulator.explicitData_eq_red
#print axioms PEqualNP.InterfaceAudit.ExplicitTabulator.tabulateEncoded_spec
#print axioms PEqualNP.InterfaceAudit.ExplicitTabulator.explicitEncoded_eq_red
#print axioms PEqualNP.InterfaceAudit.ExplicitTabulator.cpt_tabulateClocked
#print axioms PEqualNP.InterfaceAudit.ExplicitTabulator.cpt_tabulateEncoded

