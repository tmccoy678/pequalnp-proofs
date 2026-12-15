import PEqualNP.InterfaceAudit.BinaryRound
import PEqualNP.Library.L099
import PEqualNP.Library.Universal.PrimsCPT

/-!
# Return from temporary width

One long-division round may produce a padded `(m + 1)`-bit remainder. Once its
value is below an `m`-bit positive divisor, the high digit is proved zero and
can be shed. The remainder then returns to the divisor's width without
changing numeric meaning.
-/

namespace PEqualNP.InterfaceAudit.WidthReturn

open PEqualNP.Library PEqualNP.Library.Machines
open PEqualNP.Library.Universal
open PEqualNP.InterfaceAudit.BinaryDivision

/-- Remove the highest digit of a little-endian string. -/
def dropHigh (w : List Bool) : List Bool := w.reverse.tail.reverse

theorem reverse_tail_reverse_cons (b : Bool) (w : List Bool) :
    dropHigh (w ++ [b]) = w := by
  simp [dropHigh]

theorem value_append (w : List Bool) (b : Bool) :
    value (w ++ [b]) = value w + 2 ^ w.length * (if b then 1 else 0) := by
  induction w with
  | nil => cases b <;> simp [value, Nat.bit]
  | cons a w ih =>
    simp only [List.cons_append, value, List.foldr_cons]
    change Nat.bit a (value (w ++ [b])) =
      Nat.bit a (value w) + 2 ^ (w.length + 1) * (if b then 1 else 0)
    rw [ih, pow_succ]
    cases a <;> cases b <;> simp [Nat.bit] <;> ring

theorem value_append_false (w : List Bool) : value (w ++ [false]) = value w := by
  simp [value_append]

theorem reverse_head_false_of_value_lt (w : List Bool) (m : ℕ)
    (hlen : w.length = m + 1) (hval : value w < 2 ^ m) :
    w.reverse.headD false = false := by
  have hrev : w.reverse ≠ [] := by
    intro h
    have : w = [] := by simpa using congrArg List.reverse h
    simp [this] at hlen
  obtain ⟨b, r, hr⟩ := List.exists_cons_of_ne_nil hrev
  have hw : w = r.reverse ++ [b] := by
    have := congrArg List.reverse hr
    simpa using this
  have hrlen : r.length = m := by
    rw [hw] at hlen
    simp at hlen
    omega
  rw [hw, value_append, List.length_reverse, hrlen] at hval
  rw [hr]
  cases b
  · rfl
  · simp at hval

theorem dropHigh_value (w : List Bool) (m : ℕ)
    (hlen : w.length = m + 1) (hval : value w < 2 ^ m) :
    value (dropHigh w) = value w := by
  have hrev : w.reverse ≠ [] := by
    intro h
    have : w = [] := by simpa using congrArg List.reverse h
    simp [this] at hlen
  obtain ⟨b, r, hr⟩ := List.exists_cons_of_ne_nil hrev
  have hw : w = r.reverse ++ [b] := by
    have := congrArg List.reverse hr
    simpa using this
  have hrlen : r.length = m := by
    rw [hw] at hlen
    simp at hlen
    omega
  rw [hw, value_append, List.length_reverse, hrlen] at hval
  have hb : b = false := by
    cases b
    · rfl
    · simp at hval
  subst b
  rw [hw, value_append_false]
  simp [dropHigh]

theorem dropHigh_length (w : List Bool) (m : ℕ) (hlen : w.length = m + 1) :
    (dropHigh w).length = m := by
  simp [dropHigh]
  omega

/-- Dropping the high digit is a literal polynomial-time TM2 computation. -/
theorem cpt_dropHigh :
    ComputableInPolyTime (fun w : List Bool => w) (fun w : List Bool => w) dropHigh := by
  have hr : ComputableInPolyTime (fun w : List Bool => w) (fun w : List Bool => w)
      (fun w => w.reverse) := PEqualNP.Library.L099
  change ComputableInPolyTime (fun w : List Bool => w) (fun w : List Bool => w)
    (fun w => ((w.reverse).tail).reverse)
  exact cpt_comp (cpt_comp hr cpt_tail) hr

end PEqualNP.InterfaceAudit.WidthReturn

#print axioms PEqualNP.InterfaceAudit.WidthReturn.reverse_head_false_of_value_lt
#print axioms PEqualNP.InterfaceAudit.WidthReturn.dropHigh_value
#print axioms PEqualNP.InterfaceAudit.WidthReturn.dropHigh_length
#print axioms PEqualNP.InterfaceAudit.WidthReturn.cpt_dropHigh

