import Mathlib.Tactic

/-!
# Sequence lift for a checked one-step machine invariant

This theorem is deliberately independent of the SIM-T2 implementation.  It
turns one checked step law into the corresponding arbitrary finite sequence
law without reopening the step's encoding, lookup, or cost proof.
-/

namespace PEqualNP.InterfaceAudit.SIMT2Compatibility

variable {State Op View Symbol : Type}

/-- Lift a one-step state/view/suffix/conservation/budget law through `foldl`.

`view` may include both the logical stack and the emitted output list. `tail`
is the unread raw suffix. `bits` is a conserved quantity such as
`consumed + unread.length`. `charge` is an accumulated work bill, and `budget`
is the maximum new bill of one operation.
-/
theorem sequence_lift
    (tick : State → Op → State)
    (plain : View → Op → View)
    (view : State → View)
    (tail : State → List Symbol)
    (bits charge : State → ℕ)
    (budget : Op → ℕ)
    (hstep : ∀ q a,
      view (tick q a) = plain (view q) a ∧
      List.IsSuffix (tail (tick q a)) (tail q) ∧
      bits (tick q a) = bits q ∧
      charge (tick q a) ≤ charge q + budget a)
    (ops : List Op) (q : State) :
    view (ops.foldl tick q) = ops.foldl plain (view q) ∧
    List.IsSuffix (tail (ops.foldl tick q)) (tail q) ∧
    bits (ops.foldl tick q) = bits q ∧
    charge (ops.foldl tick q) ≤ charge q + (ops.map budget).sum := by
  induction ops generalizing q with
  | nil => simp
  | cons a ops ih =>
      rcases hstep q a with ⟨hview, htail, hbits, hcharge⟩
      rcases ih (tick q a) with
        ⟨hview_rest, htail_rest, hbits_rest, hcharge_rest⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · simpa only [List.foldl_cons, hview] using hview_rest
      · simpa only [List.foldl_cons] using htail_rest.trans htail
      · simpa only [List.foldl_cons] using hbits_rest.trans hbits
      · simp only [List.foldl_cons, List.map_cons, List.sum_cons]
        calc
          charge (ops.foldl tick (tick q a))
              ≤ charge (tick q a) + (ops.map budget).sum := hcharge_rest
          _ ≤ (charge q + budget a) + (ops.map budget).sum :=
              Nat.add_le_add_right hcharge _
          _ = charge q + (budget a + (ops.map budget).sum) := by omega

/-- The unread result is an actual suffix: some consumed prefix followed by
the final unread body reconstructs the original raw input. -/
theorem sequence_lift_consumed_prefix
    (tick : State → Op → State)
    (plain : View → Op → View)
    (view : State → View)
    (tail : State → List Symbol)
    (bits charge : State → ℕ)
    (budget : Op → ℕ)
    (hstep : ∀ q a,
      view (tick q a) = plain (view q) a ∧
      List.IsSuffix (tail (tick q a)) (tail q) ∧
      bits (tick q a) = bits q ∧
      charge (tick q a) ≤ charge q + budget a)
    (ops : List Op) (q : State) :
    ∃ consumed,
      consumed ++ tail (ops.foldl tick q) = tail q := by
  have h := (sequence_lift tick plain view tail bits charge budget hstep ops q).2.1
  exact h

end PEqualNP.InterfaceAudit.SIMT2Compatibility

#print axioms PEqualNP.InterfaceAudit.SIMT2Compatibility.sequence_lift
#print axioms PEqualNP.InterfaceAudit.SIMT2Compatibility.sequence_lift_consumed_prefix

