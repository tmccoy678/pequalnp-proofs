import Mathlib.Data.Fin.Basic

/-!
# Binary path-consistency revisions preserve the global solution set

This module isolates the general theorem exposed by the bounded Diamond Eyes
255 experiment.  A binary network assigns a relation to every ordered pair of
variables.  Revising the relation on `(i,j)` through an intermediate variable
`k` retains exactly those pairs that already belonged to the relation and have
some two-edge support through `k`.

Every global solution supplies its own intermediate value as support.  A
revision also only deletes relation pairs.  Consequently one revision, any
finite schedule of revisions, and any finite number of repeated passes preserve
the global solution set exactly.

The theorem is independent of `L_lib_896`, domain size three, SAT, or a bounded
instance family.  It does not decide whether the preserved global solution set
is empty and makes no polynomial-time join claim.
-/

namespace PEqualNP.InterfaceAudit.Experiments.BinaryPathConsistency

variable {ι α : Type*}

/-- A complete binary relation network over variables `ι` and values `α`. -/
abbrev Network (ι α : Type*) := ι → ι → α → α → Prop

/-- A global assignment satisfies every ordered binary relation. -/
def Satisfies (R : Network ι α) (a : ι → α) : Prop :=
  ∀ i j, R i j (a i) (a j)

/--
Revise the relation on `(i,j)` through `k`.  Relations on every other ordered
pair are unchanged.
-/
def revise (R : Network ι α) (i j k : ι) [DecidableEq ι] : Network ι α :=
  fun x y p q =>
    R x y p q ∧
      if x = i ∧ y = j then ∃ r, R i k p r ∧ R k j r q else True

/-- One scheduled path-consistency revision. -/
abbrev Revision (ι : Type*) := ι × ι × ι

/-- Apply an arbitrary finite schedule of revisions. -/
def run [DecidableEq ι] : List (Revision ι) → Network ι α → Network ι α
  | [], R => R
  | (i, j, k) :: schedule, R => run schedule (revise R i j k)

theorem revise_le (R : Network ι α) (i j k : ι) [DecidableEq ι] :
    ∀ x y p q, revise R i j k x y p q → R x y p q := by
  intro x y p q h
  exact h.1

theorem satisfies_revise (R : Network ι α) (a : ι → α) (i j k : ι)
    [DecidableEq ι] (ha : Satisfies R a) : Satisfies (revise R i j k) a := by
  intro x y
  refine ⟨ha x y, ?_⟩
  split
  · rename_i hxy
    refine ⟨a k, ?_, ?_⟩
    · simpa [hxy.1] using ha x k
    · simpa [hxy.2] using ha k y
  · trivial

theorem satisfies_of_revise (R : Network ι α) (a : ι → α) (i j k : ι)
    [DecidableEq ι] (ha : Satisfies (revise R i j k) a) : Satisfies R a := by
  intro x y
  exact (ha x y).1

theorem satisfies_revise_iff (R : Network ι α) (a : ι → α) (i j k : ι)
    [DecidableEq ι] :
    Satisfies (revise R i j k) a ↔ Satisfies R a :=
  ⟨satisfies_of_revise R a i j k, satisfies_revise R a i j k⟩

theorem satisfies_run_iff [DecidableEq ι] (schedule : List (Revision ι))
    (R : Network ι α) (a : ι → α) :
    Satisfies (run schedule R) a ↔ Satisfies R a := by
  induction schedule generalizing R with
  | nil => rfl
  | cons step schedule ih =>
      rcases step with ⟨i, j, k⟩
      rw [run, ih, satisfies_revise_iff]

/-- The natural join, represented extensionally as its global assignments. -/
def join (R : Network ι α) : Set (ι → α) :=
  {a | Satisfies R a}

/-- Any finite revision schedule preserves the natural join exactly. -/
theorem join_run_eq [DecidableEq ι] (schedule : List (Revision ι))
    (R : Network ι α) :
    join (run schedule R) = join R := by
  ext a
  exact satisfies_run_iff schedule R a

/-- Repeat one fixed finite revision pass. -/
def rounds [DecidableEq ι] (pass : List (Revision ι)) : Nat → Network ι α → Network ι α
  | 0, R => R
  | n + 1, R => rounds pass n (run pass R)

/-- Repeating any fixed finite pass any finite number of times remains lossless. -/
theorem join_iterate_run_eq [DecidableEq ι] (pass : List (Revision ι))
    (n : Nat) (R : Network ι α) :
    join (rounds pass n R) = join R := by
  induction n generalizing R with
  | zero => rfl
  | succ n ih =>
      rw [rounds, ih, join_run_eq]

end PEqualNP.InterfaceAudit.Experiments.BinaryPathConsistency
