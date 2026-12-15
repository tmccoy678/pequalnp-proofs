import PEqualNP.InterfaceAudit.BinarySubtract
import PEqualNP.Library.Universal.PrimsCPT

/-!
# One certified binary-division round

The temporary remainder is compared with the divisor. The paid branch
subtracts once; the other branch preserves it. The result is returned together
with the quotient bit. When the temporary remainder is below twice the
positive divisor, this is exactly one long-division round.
-/

namespace PEqualNP.InterfaceAudit.BinaryRound

open PEqualNP.Library PEqualNP.Library.Machines
open PEqualNP.Library.Universal
open PEqualNP.MetaComplexity.Helpers.Machines
open PEqualNP.InterfaceAudit.BinaryDivision
open PEqualNP.InterfaceAudit.BinaryCompare
open PEqualNP.InterfaceAudit.BinarySubtract

def takeSub (p : List Bool × List Bool) : Bool := decide (value p.2 ≤ value p.1)

def round (p : List Bool × List Bool) : List Bool × List Bool :=
  (if takeSub p then subZipped p else p.1, [takeSub p])

theorem round_value (p : List Bool × List Bool) (_hk : 0 < value p.2)
    (ht : value p.1 < 2 * value p.2) :
    value (round p).1 = value p.1 % value p.2 := by
  by_cases h : value p.2 ≤ value p.1
  · have hs : value p.1 - value p.2 < value p.2 := by omega
    simp only [round, takeSub, decide_eq_true h, ite_true, subZipped_value p h]
    rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt hs]
  · have hlt : value p.1 < value p.2 := by omega
    simp only [round, takeSub, decide_eq_false h]
    exact (Nat.mod_eq_of_lt hlt).symm

theorem round_lt (p : List Bool × List Bool) (hk : 0 < value p.2)
    (ht : value p.1 < 2 * value p.2) : value (round p).1 < value p.2 := by
  rw [round_value p hk ht]
  exact Nat.mod_lt _ hk

theorem round_bit (p : List Bool × List Bool) :
    (round p).2 = [decide (value p.2 ≤ value p.1)] := by
  rfl

theorem round_fst_length (p : List Bool × List Bool) (hlen : p.2.length ≤ p.1.length) :
    (round p).1.length = p.1.length := by
  by_cases h : takeSub p
  · simp [round, h, subZipped_length, max_eq_left hlen]
  · simp [round, h]

/-- Lift the plain-string selector to functions whose input is a pair. -/
theorem pair_sel {f a b : List Bool × List Bool → List Bool}
    (hf : ComputableInPolyTime encodePair (fun w : List Bool => w) f)
    (ha : ComputableInPolyTime encodePair (fun w : List Bool => w) a)
    (hb : ComputableInPolyTime encodePair (fun w : List Bool => w) b) :
    ComputableInPolyTime encodePair (fun w : List Bool => w)
      (fun p => sel (f p) (a p) (b p)) := by
  refine cpt_congr
    (cpt_comp cpt_pack
      (cpt_sel (cpt_comp cpt_unpack hf) (cpt_comp cpt_unpack ha) (cpt_comp cpt_unpack hb))) ?_
  intro p
  simp only [unpack_pack]

theorem cpt_takeSub :
    ComputableInPolyTime encodePair Computability.encodeBool takeSub := by
  change ComputableInPolyTime encodePair Computability.encodeBool
    (fun p : List Bool × List Bool => decide (value p.2 ≤ value p.1))
  exact cpt_comp cpt_swap cpt_valueLE

/-- One branch-correct long-division round is computed by an actual polynomial-time TM2. -/
theorem cpt_round : ComputableInPolyTime encodePair encodePair round := by
  have hflag : ComputableInPolyTime encodePair (fun w : List Bool => w)
      (fun p => if takeSub p then [true] else []) := cpt_bitFlag cpt_takeSub
  have hrem : ComputableInPolyTime encodePair (fun w : List Bool => w)
      (fun p => if takeSub p then subZipped p else p.1) := by
    have hs := pair_sel hflag cpt_fst cpt_subZipped
    refine cpt_congr hs ?_
    intro p
    cases takeSub p <;> simp [sel]
  have hbit : ComputableInPolyTime encodePair (fun w : List Bool => w)
      (fun p => [takeSub p]) := cpt_bit_of_dec cpt_takeSub
  exact pair_prod hrem hbit

end PEqualNP.InterfaceAudit.BinaryRound

#print axioms PEqualNP.InterfaceAudit.BinaryRound.round_value
#print axioms PEqualNP.InterfaceAudit.BinaryRound.round_lt
#print axioms PEqualNP.InterfaceAudit.BinaryRound.round_fst_length
#print axioms PEqualNP.InterfaceAudit.BinaryRound.cpt_round

