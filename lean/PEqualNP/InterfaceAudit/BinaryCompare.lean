import PEqualNP.MetaComplexity.Helpers.Machines.Zip
import PEqualNP.MetaComplexity.Helpers.Machines.Codec
import PEqualNP.MetaComplexity.Helpers.Machines.Glue
import PEqualNP.Library.Machines.ComposeRun
import PEqualNP.InterfaceAudit.BinaryDivision

/-!
# Finite-state comparison of binary naturals

The inputs are little-endian bit strings. Padded zip aligns their digits; a
single Boolean state remembers the comparison of the low prefix and is
overwritten by every differing higher digit. Thus the last differing digit
decides, exactly as binary order requires.
-/

namespace PEqualNP.InterfaceAudit.BinaryCompare

open PEqualNP.Library PEqualNP.Library.Machines
open PEqualNP.MetaComplexity.Helpers.Machines
open PEqualNP.InterfaceAudit.BinaryDivision

abbrev DigitPair := Option Bool × Option Bool

def digit (b : Option Bool) : Bool := b.getD false

/-- Update the low-prefix comparison with one higher pair of digits. -/
def next (q : Bool) (p : DigitPair) : Bool :=
  if digit p.1 = digit p.2 then q else !digit p.1 && digit p.2

def leftValue (z : List DigitPair) : ℕ := value (z.map fun p => digit p.1)
def rightValue (z : List DigitPair) : ℕ := value (z.map fun p => digit p.2)

def state (q : Bool) (z : List DigitPair) : Bool := z.foldl next q

theorem state_spec (q : Bool) (z : List DigitPair) :
    state q z = decide
      (leftValue z < rightValue z ∨ (leftValue z = rightValue z ∧ q = true)) := by
  induction z generalizing q with
  | nil => cases q <;> simp [state, leftValue, rightValue, value]
  | cons p z ih =>
    change state (next q p) z =
      decide
        (Nat.bit (digit p.1) (leftValue z) < Nat.bit (digit p.2) (rightValue z) ∨
          (Nat.bit (digit p.1) (leftValue z) = Nat.bit (digit p.2) (rightValue z) ∧ q = true))
    rw [ih (next q p)]
    congr 1
    cases h1 : digit p.1 <;> cases h2 : digit p.2 <;> cases q <;>
      simp [next, Nat.bit, h1, h2] <;> omega

def δle (q : Bool) (p : DigitPair) : Bool × Option Bool := (next q p, none)
def finLe (q : Bool) : Option Bool := some q

theorem run_eq_state (q : Bool) (z : List DigitPair) :
    fstRun δle finLe q z = [state q z] := by
  induction z generalizing q with
  | nil => rfl
  | cons p z ih => simpa [fstRun, δle, state] using ih (next q p)

def zipped (p : List Bool × List Bool) : List DigitPair :=
  List.zipWithAll Prod.mk p.1 p.2

theorem zipped_values : ∀ p : List Bool × List Bool,
    leftValue (zipped p) = value p.1 ∧ rightValue (zipped p) = value p.2
  | ([], []) => by simp [zipped, leftValue, rightValue, value]
  | (a :: x, []) => by
      obtain ⟨h1, h2⟩ := zipped_values (x, [])
      have ha := congrArg (Nat.bit a) h1
      have hz := congrArg (Nat.bit false) h2
      constructor
      · simpa [zipped, leftValue, value, digit] using ha
      · simpa [zipped, rightValue, value, digit] using hz
  | ([], b :: y) => by
      obtain ⟨h1, h2⟩ := zipped_values ([], y)
      have hz := congrArg (Nat.bit false) h1
      have hb := congrArg (Nat.bit b) h2
      constructor
      · simpa [zipped, leftValue, value, digit] using hz
      · simpa [zipped, rightValue, value, digit] using hb
  | (a :: x, b :: y) => by
      obtain ⟨h1, h2⟩ := zipped_values (x, y)
      have ha := congrArg (Nat.bit a) h1
      have hb := congrArg (Nat.bit b) h2
      constructor
      · simpa [zipped, leftValue, value, digit] using ha
      · simpa [zipped, rightValue, value, digit] using hb

theorem decide_iff {P Q : Prop} [Decidable P] [Decidable Q] (h : P ↔ Q) :
    decide P = decide Q := by
  by_cases hP : P
  · have hQ : Q := h.mp hP
    simp [hP, hQ]
  · have hQ : ¬ Q := fun hq => hP (h.mpr hq)
    simp [hP, hQ]

theorem run_zipped (p : List Bool × List Bool) :
    fstRun δle finLe true (zipped p) = [decide (value p.1 ≤ value p.2)] := by
  rw [run_eq_state, state_spec]
  obtain ⟨h1, h2⟩ := zipped_values p
  rw [h1, h2]
  simp only [eq_self, and_true]
  have horder : (value p.1 < value p.2 ∨ value p.1 = value p.2) ↔
      value p.1 ≤ value p.2 := by omega
  exact congrArg (fun b => [b]) (decide_iff horder)

/-- Numerical comparison of little-endian binary strings is polynomial-time computable. -/
theorem cpt_valueLE :
    ComputableInPolyTime encodePair Computability.encodeBool
      (fun p : List Bool × List Bool => decide (value p.1 ≤ value p.2)) := by
  have hz : ComputableInPolyTime encodePair (fun z : List DigitPair => z) zipped := by
    exact zip_polyTime (A := Bool) (B := Bool)
  have hc : ComputableInPolyTime (fun z : List DigitPair => z) Computability.encodeBool
      (fun z => state true z) := by
    refine fst_polyTime _ _ _ δle finLe true ?_
    intro z
    exact (run_eq_state true z).symm
  refine cpt_congr (cpt_comp hz hc) ?_
  intro p
  rw [state_spec]
  obtain ⟨h1, h2⟩ := zipped_values p
  rw [h1, h2]
  simp only [eq_self, and_true]
  have horder : (value p.1 < value p.2 ∨ value p.1 = value p.2) ↔
      value p.1 ≤ value p.2 := by omega
  exact decide_iff horder

end PEqualNP.InterfaceAudit.BinaryCompare

#print axioms PEqualNP.InterfaceAudit.BinaryCompare.state_spec
#print axioms PEqualNP.InterfaceAudit.BinaryCompare.zipped_values
#print axioms PEqualNP.InterfaceAudit.BinaryCompare.cpt_valueLE

