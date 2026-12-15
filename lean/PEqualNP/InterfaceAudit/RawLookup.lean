import PEqualNP.InterfaceAudit.LogClock

/-!
# Raw bit lookup under a unary clock

The explicit graph body is a plain bit string. A unary clock advances `tail`
once per mark and returns the next bit, with `false` as the exact out-of-range
default used by the hub predicate.
-/

namespace PEqualNP.InterfaceAudit.RawLookup

open PEqualNP.Library PEqualNP.Library.Machines
open PEqualNP.Library.Universal
open PEqualNP.InterfaceAudit.RegenerativeState

local notation "CPTs" =>
  ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)

def dataBits (w : List Bool) : List Bool := (unpairB w).1
def indexClock (w : List Bool) : List Bool := (unpairB w).2

def rawLookup (w : List Bool) : List Bool :=
  [(dataBits w).getD (indexClock w).length false]

theorem tail_iter (m : ℕ) (w : List Bool) : List.tail^[m] w = w.drop m := by
  induction m generalizing w with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply]
    cases w with
    | nil => exact Function.iterate_fixed rfl m
    | cons b w => simpa using ih w

theorem head_drop (w : List Bool) (m : ℕ) :
    (w.drop m).headD false = w.getD m false := by
  induction w generalizing m with
  | nil => simp
  | cons b w _ =>
    cases m with
    | zero => rfl
    | succ m => simp

theorem rawLookup_pair (x clock : List Bool) :
    rawLookup (pairB x clock) = [x.getD clock.length false] := by
  simp [rawLookup, dataBits, indexClock, unpairB_pairB]

theorem cpt_rawLookup : CPTs rawLookup := by
  have hx : CPTs dataBits := cpt_unpairB1
  have hi : CPTs indexClock := cpt_unpairB2
  have htail := cpt_iterLen cpt_tail (fun z => by simp) hi hx
  have hhead := cpt_comp htail cpt_nextBit
  exact PEqualNP.Library.SearchHelpers.TwoSat.cptG hhead (fun w => by
    simp [rawLookup, dataBits, indexClock, tail_iter])

end PEqualNP.InterfaceAudit.RawLookup

#print axioms PEqualNP.InterfaceAudit.RawLookup.head_drop
#print axioms PEqualNP.InterfaceAudit.RawLookup.cpt_rawLookup

