import PEqualNP.InterfaceAudit.CoordinatePeel

/-!
# Ternary digits by repeated certified return

The hub predicate uses `(a / 3 ^ t) % 3`. One fixed-width division by three
returns the quotient without growing it; bounded iteration reaches position
`t`, and one final remainder returns the requested ternary digit.
-/

namespace PEqualNP.InterfaceAudit.TernaryDigit

open PEqualNP.Library PEqualNP.Library.Machines
open PEqualNP.Library.Universal
open PEqualNP.InterfaceAudit.BinaryDivision
open PEqualNP.InterfaceAudit.RegenerativeState

local notation "CPTs" =>
  ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)

def three : List Bool := (3 : ℕ).bits

theorem three_value : value three = 3 := value_bits 3
theorem three_pos : 0 < value three := by rw [three_value]; decide

def div3 (w : List Bool) : List Bool := (divisionResult (w, three)).1
def rem3 (w : List Bool) : List Bool := (divisionResult (w, three)).2

theorem div3_value (w : List Bool) : value (div3 w) = value w / 3 := by
  have h := (divisionResult_spec (w, three) three_pos).1
  simpa [div3, three_value] using h

theorem rem3_value (w : List Bool) : value (rem3 w) = value w % 3 := by
  have h := (divisionResult_spec (w, three) three_pos).2
  simpa [rem3, three_value] using h

theorem div3_length (w : List Bool) : (div3 w).length = w.length := by
  simpa [div3] using (divisionResult_lengths (w, three) three_pos).1

theorem cpt_div3 : CPTs div3 := by
  have h : ComputableInPolyTime (fun w : List Bool => w) encodePair
      (fun w => divisionResult (w, three)) :=
    cpt_comp (cpt_pair cpt_id (cpt_const three)) cpt_divisionResult
  exact PEqualNP.Library.SearchHelpers.TwoSat.cptG
    (cpt_comp h cpt_fst) (fun _ => rfl)

theorem cpt_rem3 : CPTs rem3 := by
  have h : ComputableInPolyTime (fun w : List Bool => w) encodePair
      (fun w => divisionResult (w, three)) :=
    cpt_comp (cpt_pair cpt_id (cpt_const three)) cpt_divisionResult
  exact PEqualNP.Library.SearchHelpers.TwoSat.cptG
    (cpt_comp h cpt_snd) (fun _ => rfl)

theorem div3_iter_value (a : List Bool) (t : ℕ) :
    value (div3^[t] a) = value a / 3 ^ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', div3_value, ih, pow_succ,
      Nat.div_div_eq_div_mul]

theorem lt_log3_iff_active (k t : ℕ) :
    t < Nat.log 3 k ↔ 3 ≤ k / 3 ^ t := by
  calc
    t < Nat.log 3 k ↔ 0 < Nat.log 3 k - t := by omega
    _ ↔ 0 < Nat.log 3 (k / 3 ^ t) := by rw [Nat.log_div_base_pow]
    _ ↔ 3 ≤ k / 3 ^ t := by simp [Nat.log_pos_iff]

theorem log3_lt_bits_length (k : ℕ) (hpos : 0 < k) :
    Nat.log 3 k < k.bits.length := by
  have hbase : Nat.log 3 k ≤ Nat.log 2 k :=
    Nat.log_anti_left (n := k) (by decide) (by decide)
  have hk : k ≠ 0 := Nat.ne_of_gt hpos
  have hsize : Nat.log2 k < k.size :=
    (Nat.log2_lt hk).2 (Nat.lt_size_self k)
  rw [Nat.log2_eq_log_two, ← Nat.size_eq_bits_len] at hsize
  exact hbase.trans_lt hsize

def iterDiv3 (w : List Bool) : List Bool :=
  div3^[(unpairB w).2.length] (unpairB w).1

theorem cpt_iterDiv3 : CPTs iterDiv3 := by
  exact cpt_iterLen cpt_div3 (fun w => (div3_length w).le) cpt_unpairB2 cpt_unpairB1

def digit (w : List Bool) : List Bool := rem3 (iterDiv3 w)

theorem digit_value (a clock : List Bool) :
    value (digit (pairB a clock)) = (value a / 3 ^ clock.length) % 3 := by
  rw [digit, iterDiv3, unpairB_pairB, rem3_value, div3_iter_value]

theorem cpt_digit : CPTs digit := by
  exact PEqualNP.Library.SearchHelpers.TwoSat.cptG
    (cpt_comp cpt_iterDiv3 cpt_rem3) (fun _ => rfl)

def active (w : List Bool) : Bool :=
  decide (value three ≤ value (iterDiv3 w))

theorem active_pair (k clock : List Bool) :
    active (pairB k clock) = decide (clock.length < Nat.log 3 (value k)) := by
  simp only [active, three_value, iterDiv3, unpairB_pairB, div3_iter_value]
  apply Bool.eq_iff_iff.mpr
  simpa only [decide_eq_true_eq] using
    (lt_log3_iff_active (value k) clock.length).symm

theorem cpt_activeFlag : CPTs (fun w => bflag (active w)) := by
  have hdec : ComputableInPolyTime (fun w : List Bool => w) Computability.encodeBool active := by
    have hraw := cpt_comp (cpt_pair cpt_iterDiv3 (cpt_const three))
      PEqualNP.InterfaceAudit.BinaryRound.cpt_takeSub
    exact PEqualNP.Library.SearchHelpers.TwoSat.cptG hraw (fun _ => rfl)
  exact PEqualNP.Library.SearchHelpers.TwoSat.cptG (cpt_bitFlag hdec) (fun _ => rfl)

end PEqualNP.InterfaceAudit.TernaryDigit

#print axioms PEqualNP.InterfaceAudit.TernaryDigit.div3_iter_value
#print axioms PEqualNP.InterfaceAudit.TernaryDigit.digit_value
#print axioms PEqualNP.InterfaceAudit.TernaryDigit.lt_log3_iff_active
#print axioms PEqualNP.InterfaceAudit.TernaryDigit.active_pair
#print axioms PEqualNP.InterfaceAudit.TernaryDigit.cpt_digit
#print axioms PEqualNP.InterfaceAudit.TernaryDigit.cpt_activeFlag

