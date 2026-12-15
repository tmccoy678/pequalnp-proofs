import PEqualNP.InterfaceAudit.GraphGeometry

/-!
# Binary-to-unary return under an explicit bound

Coordinates are converted to unary only while an explicit graph-local clock is
available. The final binary remainder is a completion certificate: zero means
the unary body is exact; nonzero means the requested coordinate exceeded the
bound.
-/

namespace PEqualNP.InterfaceAudit.BoundedUnary

open PEqualNP.Library PEqualNP.Library.Machines
open PEqualNP.Library.Universal
open PEqualNP.InterfaceAudit.BinaryDivision
open PEqualNP.InterfaceAudit.BinarySubtract
open PEqualNP.InterfaceAudit.RegenerativeState

local notation "CPTs" =>
  ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)

def one : List Bool := [true]

def dec (w : List Bool) : List Bool :=
  if positiveBits w then subZipped (w, one) else w

theorem one_value : value one = 1 := by rfl

theorem dec_value (w : List Bool) : value (dec w) = value w - 1 := by
  by_cases h : positiveBits w = true
  · have hpos := (positiveBits_iff w).mp h
    have hle : value one ≤ value w := by rw [one_value]; omega
    simp only [dec, h, ite_true]
    rw [subZipped_value (w, one) hle, one_value]
  · have hf : positiveBits w = false := by cases hw : positiveBits w <;> simp_all
    have hz : value w = 0 := by
      have hn : ¬(0 < value w) := by
        intro hp
        exact h ((positiveBits_iff w).mpr hp)
      omega
    simp [dec, hf, hz]

theorem dec_length (w : List Bool) : (dec w).length = w.length := by
  by_cases h : positiveBits w = true
  · have hpos := (positiveBits_iff w).mp h
    have hne : w ≠ [] := by
      intro hw
      simp [hw, value] at hpos
    have hlen : 1 ≤ w.length := by
      cases w with
      | nil => exact (hne rfl).elim
      | cons b w => simp
    simp [dec, h, subZipped_length, one, max_eq_left hlen]
  · have hf : positiveBits w = false := by cases hw : positiveBits w <;> simp_all
    simp [dec, hf]

theorem cpt_dec : CPTs dec := by
  have hflag : CPTs (fun w => bflag (positiveBits w)) :=
    PEqualNP.Library.SearchHelpers.TwoSat.cptG
      (cpt_bitFlag cpt_positiveBits) (fun _ => rfl)
  have hsub : CPTs (fun w => subZipped (w, one)) :=
    cpt_comp (cpt_pair cpt_id (cpt_const one)) cpt_subZipped
  exact PEqualNP.Library.SearchHelpers.TwoSat.cptG
    (cpt_sel hflag cpt_id hsub) (fun w => by
      cases h : positiveBits w <;> simp [dec, h, sel, bflag])

structure CountState where
  current : ℕ
  marks : ℕ
  deriving DecidableEq, Repr

def countStep (s : CountState) : CountState :=
  if 0 < s.current then ⟨s.current - 1, s.marks + 1⟩ else s

theorem count_iter (n c m : ℕ) :
    countStep^[m] ⟨n, c⟩ = ⟨n - m, c + min n m⟩ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih]
    by_cases h : m < n
    · have hp : 0 < n - m := by omega
      have hm : min n m = m := Nat.min_eq_right (by omega)
      have hms : min n (m + 1) = m + 1 := Nat.min_eq_right (by omega)
      simp [countStep, hp, hm, hms]
      omega
    · have hz : n - m = 0 := by omega
      have hm : min n m = n := Nat.min_eq_left (by omega)
      have hms : min n (m + 1) = n := Nat.min_eq_left (by omega)
      simp [countStep, hz, hm, hms]
      omega

structure CountBits where
  current : List Bool
  marks : List Bool
  deriving DecidableEq, Repr

def encodeCount (s : CountBits) : List Bool := pairB s.current s.marks
def decodeCount (w : List Bool) : CountBits := ⟨(unpairB w).1, (unpairB w).2⟩

@[simp] theorem decode_encodeCount (s : CountBits) : decodeCount (encodeCount s) = s := by
  simp [decodeCount, encodeCount, unpairB_pairB]

def countBitsStep (s : CountBits) : CountBits :=
  if positiveBits s.current then ⟨dec s.current, true :: s.marks⟩ else s

def countLengths (s : CountBits) : CountState := ⟨value s.current, s.marks.length⟩

theorem countBitsStep_lengths (s : CountBits) :
    countLengths (countBitsStep s) = countStep (countLengths s) := by
  by_cases h : positiveBits s.current = true
  · have hp := (positiveBits_iff s.current).mp h
    simp [countBitsStep, countLengths, countStep, h, hp, dec_value]
  · have hf : positiveBits s.current = false := by
      cases hc : positiveBits s.current <;> simp_all
    have hz : value s.current = 0 := by
      have hn : ¬(0 < value s.current) := by
        intro hp
        exact h ((positiveBits_iff s.current).mpr hp)
      omega
    simp [countBitsStep, countLengths, countStep, hf, hz]

theorem countBits_iter_lengths (s : CountBits) (m : ℕ) :
    countLengths (countBitsStep^[m] s) = countStep^[m] (countLengths s) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      countBitsStep_lengths, ih]

def countCodeStep (w : List Bool) : List Bool :=
  if encodeCount (decodeCount w) = w then encodeCount (countBitsStep (decodeCount w)) else w

theorem countCodeStep_encode (s : CountBits) :
    countCodeStep (encodeCount s) = encodeCount (countBitsStep s) := by
  simp [countCodeStep]

theorem countCode_iter_encode (s : CountBits) (m : ℕ) :
    countCodeStep^[m] (encodeCount s) = encodeCount (countBitsStep^[m] s) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
      countCodeStep_encode]

theorem encodeCount_length (s : CountBits) :
    (encodeCount s).length = 2 * s.current.length + s.marks.length + 1 := by
  simp [encodeCount, pairB_length]

theorem countCodeStep_length (w : List Bool) :
    (countCodeStep w).length ≤ w.length + 1 := by
  by_cases hc : encodeCount (decodeCount w) = w
  · simp only [countCodeStep, hc, ite_true]
    calc
      (encodeCount (countBitsStep (decodeCount w))).length ≤
          (encodeCount (decodeCount w)).length + 1 := by
        rw [encodeCount_length, encodeCount_length]
        by_cases hp : positiveBits (decodeCount w).current = true
        · rw [show countBitsStep (decodeCount w) =
              ⟨dec (decodeCount w).current, true :: (decodeCount w).marks⟩ by
              simp [countBitsStep, hp]]
          simp [dec_length]
          omega
        · have hf : positiveBits (decodeCount w).current = false := by
              cases h : positiveBits (decodeCount w).current <;> simp_all
          rw [show countBitsStep (decodeCount w) = decodeCount w by
              simp [countBitsStep, hf]]
          omega
      _ = w.length + 1 := by rw [hc]
  · simp [countCodeStep, hc]

theorem cpt_countCodeStep : CPTs countCodeStep := by
  have hcur : CPTs (fun w => (decodeCount w).current) := cpt_unpairB1
  have hmarks : CPTs (fun w => (decodeCount w).marks) := cpt_unpairB2
  have henc : CPTs (fun w => encodeCount (decodeCount w)) := cpt_pairB2 hcur hmarks
  have hcanonical := PEqualNP.Library.SearchHelpers.TwoSat.cpt_eqF henc cpt_id
  have hpositive : CPTs (fun w => bflag (positiveBits (decodeCount w).current)) :=
    PEqualNP.Library.SearchHelpers.TwoSat.cptG
      (cpt_bitFlag (cpt_comp hcur cpt_positiveBits)) (fun _ => rfl)
  have hdec : CPTs (fun w => dec (decodeCount w).current) := cpt_comp hcur cpt_dec
  have hevolved : CPTs (fun w => encodeCount
      ⟨dec (decodeCount w).current, true :: (decodeCount w).marks⟩) :=
    cpt_pairB2 hdec (cpt_cons1 true hmarks)
  have hlive : CPTs (fun w => bflag
      (decide (encodeCount (decodeCount w) = w) && positiveBits (decodeCount w).current)) :=
    PEqualNP.Library.SearchHelpers.TwoSat.cptG
      (cpt_sel hcanonical (cpt_const []) hpositive)
      (fun w => PEqualNP.Library.SearchHelpers.TwoSat.flag_and _ _)
  exact PEqualNP.Library.SearchHelpers.TwoSat.cptG
    (cpt_sel hlive cpt_id hevolved) (fun w => by
      by_cases hc : encodeCount (decodeCount w) = w
      · cases hp : positiveBits (decodeCount w).current <;>
          simp [countCodeStep, countBitsStep, hc, hp, sel, bflag]
      · simp [countCodeStep, hc, sel, bflag])

def boundedUnaryCode (w : List Bool) : List Bool :=
  countCodeStep^[(unpairB w).2.length] (encodeCount ⟨(unpairB w).1, []⟩)

theorem cpt_boundedUnaryCode : CPTs boundedUnaryCode := by
  have hcur : CPTs (fun w => (unpairB w).1) := cpt_unpairB1
  have hlim : CPTs (fun w => (unpairB w).2) := cpt_unpairB2
  have hinit : CPTs (fun w => encodeCount ⟨(unpairB w).1, []⟩) :=
    cpt_pairB2 hcur (cpt_const [])
  exact cpt_iterGrow cpt_countCodeStep 1 countCodeStep_length hlim hinit

theorem boundedUnary_lengths (target limit : List Bool) :
    let out := decodeCount (boundedUnaryCode (pairB target limit))
    value out.current = value target - limit.length ∧
      out.marks.length = min (value target) limit.length := by
  rw [boundedUnaryCode, unpairB_pairB, countCode_iter_encode, decode_encodeCount]
  change value (countBitsStep^[limit.length] ⟨target, []⟩).current =
      value target - limit.length ∧
    (countBitsStep^[limit.length] ⟨target, []⟩).marks.length =
      min (value target) limit.length
  have h := countBits_iter_lengths ⟨target, []⟩ limit.length
  rw [count_iter] at h
  simp only [countLengths, List.length_nil, Nat.zero_add] at h
  exact ⟨congrArg CountState.current h, congrArg CountState.marks h⟩

end PEqualNP.InterfaceAudit.BoundedUnary

#print axioms PEqualNP.InterfaceAudit.BoundedUnary.dec_value
#print axioms PEqualNP.InterfaceAudit.BoundedUnary.count_iter
#print axioms PEqualNP.InterfaceAudit.BoundedUnary.boundedUnary_lengths
#print axioms PEqualNP.InterfaceAudit.BoundedUnary.cpt_boundedUnaryCode

