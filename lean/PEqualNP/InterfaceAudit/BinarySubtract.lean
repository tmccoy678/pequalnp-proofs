import PEqualNP.InterfaceAudit.BinaryCompare

/-!
# Fixed-width binary subtraction

The inputs are padded little-endian digit pairs. One Boolean state is the
borrow. Each transition emits the local difference digit and carries the next
borrow. The central invariant accounts for every processed digit exactly.
-/

namespace PEqualNP.InterfaceAudit.BinarySubtract

open PEqualNP.Library PEqualNP.Library.Machines
open PEqualNP.MetaComplexity.Helpers.Machines
open PEqualNP.InterfaceAudit.BinaryDivision
open PEqualNP.InterfaceAudit.BinaryCompare

def bitVal (b : Bool) : ℕ := if b then 1 else 0

def outBit (borrow : Bool) (p : DigitPair) : Bool :=
  if borrow then decide (digit p.1 = digit p.2) else decide (digit p.1 ≠ digit p.2)

def nextBorrow (borrow : Bool) (p : DigitPair) : Bool :=
  if borrow then !digit p.1 || digit p.2 else !digit p.1 && digit p.2

theorem digit_law (borrow : Bool) (p : DigitPair) :
    bitVal (digit p.1) + 2 * bitVal (nextBorrow borrow p) =
      bitVal (digit p.2) + bitVal (outBit borrow p) + bitVal borrow := by
  cases h1 : digit p.1 <;> cases h2 : digit p.2 <;> cases borrow <;>
    simp [bitVal, nextBorrow, outBit, h1, h2]

def subFrom : Bool → List DigitPair → List Bool
  | _, [] => []
  | borrow, p :: z => outBit borrow p :: subFrom (nextBorrow borrow p) z

def borrowFrom : Bool → List DigitPair → Bool
  | borrow, [] => borrow
  | borrow, p :: z => borrowFrom (nextBorrow borrow p) z

theorem value_cons (b : Bool) (w : List Bool) :
    value (b :: w) = bitVal b + 2 * value w := by
  cases b
  · simp [value, bitVal, Nat.bit]
  · simp [value, bitVal, Nat.bit]
    omega

theorem sub_invariant (borrow : Bool) (z : List DigitPair) :
    leftValue z + 2 ^ z.length * bitVal (borrowFrom borrow z) =
      rightValue z + value (subFrom borrow z) + bitVal borrow := by
  induction z generalizing borrow with
  | nil => cases borrow <;> simp [leftValue, rightValue, value, bitVal, borrowFrom, subFrom]
  | cons p z ih =>
    simp only [leftValue, rightValue, List.map_cons, value_cons, List.length_cons,
      subFrom, borrowFrom, pow_succ]
    have htail := ih (nextBorrow borrow p)
    have hdigit := digit_law borrow p
    calc
      bitVal (digit p.1) + 2 * leftValue z +
          (2 ^ z.length * 2) * bitVal (borrowFrom (nextBorrow borrow p) z) =
        bitVal (digit p.1) + 2 *
          (leftValue z + 2 ^ z.length *
            bitVal (borrowFrom (nextBorrow borrow p) z)) := by ring
      _ = bitVal (digit p.1) + 2 *
          (rightValue z + value (subFrom (nextBorrow borrow p) z) +
            bitVal (nextBorrow borrow p)) := by rw [htail]
      _ = (bitVal (digit p.1) + 2 * bitVal (nextBorrow borrow p)) +
          2 * (rightValue z + value (subFrom (nextBorrow borrow p) z)) := by ring
      _ = (bitVal (digit p.2) + bitVal (outBit borrow p) + bitVal borrow) +
          2 * (rightValue z + value (subFrom (nextBorrow borrow p) z)) := by rw [hdigit]
      _ = bitVal (digit p.2) + 2 * rightValue z +
          (bitVal (outBit borrow p) + 2 * value (subFrom (nextBorrow borrow p) z)) +
            bitVal borrow := by ring

def δsub (borrow : Bool) (p : DigitPair) : Bool × Option Bool :=
  (nextBorrow borrow p, some (outBit borrow p))

theorem fstRun_sub (borrow : Bool) (z : List DigitPair) :
    fstRun δsub (fun _ => none) borrow z = subFrom borrow z := by
  induction z generalizing borrow with
  | nil => rfl
  | cons p z ih => simpa [fstRun, δsub, subFrom] using ih (nextBorrow borrow p)

def subZipped (p : List Bool × List Bool) : List Bool := subFrom false (zipped p)

theorem value_lt_pow_length (w : List Bool) : value w < 2 ^ w.length := by
  induction w with
  | nil => simp [value]
  | cons b w ih =>
    rw [value_cons, List.length_cons, pow_succ]
    cases b <;> simp [bitVal] <;> omega

theorem subZipped_length (p : List Bool × List Bool) :
    (subZipped p).length = max p.1.length p.2.length := by
  rw [subZipped]
  have hsub : ∀ q z, (subFrom q z).length = z.length := by
    intro q z
    induction z generalizing q with
    | nil => rfl
    | cons a z ih => simp [subFrom, ih]
  rw [hsub]
  exact Zip.zip_length p.1 p.2

theorem subZipped_value (p : List Bool × List Bool) (h : value p.2 ≤ value p.1) :
    value (subZipped p) = value p.1 - value p.2 := by
  have hi := sub_invariant false (zipped p)
  obtain ⟨hl, hr⟩ := zipped_values p
  rw [hl, hr] at hi
  simp only [bitVal, Bool.false_eq_true, ite_false, Nat.add_zero] at hi
  have hout := value_lt_pow_length (subZipped p)
  rw [subZipped_length] at hout
  change value p.1 + 2 ^ (zipped p).length * bitVal (borrowFrom false (zipped p)) =
    value p.2 + value (subZipped p) at hi
  have hzlen : (zipped p).length = max p.1.length p.2.length := Zip.zip_length _ _
  rw [hzlen] at hi
  cases hb : borrowFrom false (zipped p)
  · simp [bitVal, hb] at hi
    omega
  · simp [bitVal, hb] at hi
    omega

/-- Fixed-width subtraction is computed by a literal finite-state machine after padded zip. -/
theorem cpt_subZipped :
    ComputableInPolyTime encodePair (fun w : List Bool => w) subZipped := by
  have hz : ComputableInPolyTime encodePair (fun z : List DigitPair => z) zipped :=
    zip_polyTime (A := Bool) (B := Bool)
  have hs : ComputableInPolyTime (fun z : List DigitPair => z) (fun w : List Bool => w)
      (subFrom false) := by
    refine fst_polyTime _ _ _ δsub (fun _ => none) false ?_
    intro z
    exact (fstRun_sub false z).symm
  change ComputableInPolyTime encodePair (fun w : List Bool => w)
    (fun p => subFrom false (zipped p))
  exact cpt_comp hz hs

end PEqualNP.InterfaceAudit.BinarySubtract

#print axioms PEqualNP.InterfaceAudit.BinarySubtract.digit_law
#print axioms PEqualNP.InterfaceAudit.BinarySubtract.sub_invariant
#print axioms PEqualNP.InterfaceAudit.BinarySubtract.subZipped_value
#print axioms PEqualNP.InterfaceAudit.BinarySubtract.cpt_subZipped

