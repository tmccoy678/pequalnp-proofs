import PEqualNP.Library.Machines.ComposeTime
import PEqualNP.Library.Machines.FirstGRun
import PEqualNP.Defs.CircuitLowerBounds

/-!
# Object-dependent TM2 composition

The internal interface keeps the tape alphabets visible, so a machine may
change representation without losing the exact object-dependent work bound.
The Boolean specialization is the public `ComputableWithin` composition used
by the reduction.
-/

namespace PEqualNP.InterfaceAudit

open Turing
open PEqualNP.CircuitLowerBounds
open PEqualNP.Library PEqualNP.Library.Machines

/-- General-alphabet form of `ComputableWithin`. -/
def ComputableWithinG {α β A B : Type}
    (ea : α → List A) (eb : β → List B) (f : α → β) (T : α → ℕ) : Prop :=
  ∃ c : TM2ComputableAux A B,
    ∀ a, Nonempty (TM2OutputsInTime c.tm ((ea a).map c.inputAlphabet.invFun)
      (some ((eb (f a)).map c.outputAlphabet.invFun)) (T a))

/-- A length-indexed time theorem gives the corresponding object-dependent
bound by evaluating it at the actual encoded input. -/
theorem computableWithinG_of_time {α β A B : Type}
    {ea : α → List A} {eb : β → List B} {f : α → β} {t : ℕ → ℕ}
    (h : ComputableInTime ea eb f t) :
    ComputableWithinG ea eb f (fun a => t (ea a).length) := by
  obtain ⟨c, hc⟩ := h
  refine ⟨c.toTM2ComputableAux, fun a => ?_⟩
  exact ⟨{
    steps := (c.outputsFun a).steps
    evals_in_steps := (c.outputsFun a).evals_in_steps
    steps_le_m := (c.outputsFun a).steps_le_m.trans (hc _)
  }⟩

/-- A polynomial-time machine gives a named polynomial object-dependent bound. -/
theorem computableWithinG_of_polyTime {α β A B : Type}
    {ea : α → List A} {eb : β → List B} {f : α → β}
    (h : ComputableInPolyTime ea eb f) :
    ∃ p : Polynomial ℕ,
      ComputableWithinG ea eb f (fun a => p.eval (ea a).length) := by
  obtain ⟨p, hp⟩ := time_of_polyTime h
  exact ⟨p, computableWithinG_of_time hp⟩

/-- Exact object-dependent composition across arbitrary internal alphabets. -/
theorem computableWithinG_comp {α β γ A B C : Type}
    (ea : α → List A) (eb : β → List B) (ec : γ → List C)
    (f : α → β) (g : β → γ) (T₁ : α → ℕ) (T₂ : β → ℕ)
    (h₁ : ComputableWithinG ea eb f T₁)
    (h₂ : ComputableWithinG eb ec g T₂) :
    ComputableWithinG ea ec (fun a => g (f a))
      (fun a => T₁ a + (2 * (eb (f a)).length + 2) + T₂ (f a)) := by
  classical
  obtain ⟨c1, hc1⟩ := h₁
  obtain ⟨c2, hc2⟩ := h₂
  let φ : c1.tm.Γ c1.tm.k₁ → c2.tm.Γ c2.tm.k₀ :=
    fun x => c2.inputAlphabet.invFun (c1.outputAlphabet x)
  let d : Option (c2.tm.Γ c2.tm.k₀) :=
    if h : Nonempty (c2.tm.Γ c2.tm.k₀) then some (Classical.choice h) else none
  have hd : d = none → IsEmpty (c2.tm.Γ c2.tm.k₀) := by
    intro h
    by_cases hn : Nonempty (c2.tm.Γ c2.tm.k₀)
    · simp [d, hn] at h
    · exact not_nonempty_iff.mp hn
  let T : α → ℕ :=
    fun a => T₁ a + (2 * (eb (f a)).length + 2) + T₂ (f a)
  have key : ∀ a, ∃ n, n ≤ T a ∧
      (flip bind (TM2.step (prog c1.tm c2.tm φ d)))^[n]
          (some (initList (comp c1.tm c2.tm φ d)
            (List.map c1.inputAlphabet.invFun (ea a)))) =
        some (haltList (comp c1.tm c2.tm φ d)
          (List.map c2.outputAlphabet.invFun (ec (g (f a))))) := by
    intro a
    obtain ⟨r1⟩ := hc1 a
    obtain ⟨r2⟩ := hc2 (f a)
    have hφ : (List.map c1.outputAlphabet.invFun (eb (f a))).map φ =
        List.map c2.inputAlphabet.invFun (eb (f a)) := by
      rw [List.map_map]
      refine List.map_congr_left fun y _ => ?_
      show c2.inputAlphabet.invFun (c1.outputAlphabet (c1.outputAlphabet.invFun y)) = _
      exact congrArg _ (c1.outputAlphabet.right_inv y)
    have h2 : (flip bind (TM2.step c2.tm.m))^[r2.steps]
        (some (initList c2.tm
          ((List.map c1.outputAlphabet.invFun (eb (f a))).map φ))) =
        some (haltList c2.tm
          (List.map c2.outputAlphabet.invFun (ec (g (f a))))) := by
      rw [hφ]
      exact r2.evals_in_steps
    obtain ⟨n, hn, -, hrun⟩ :=
      comp_run φ d hd _ _ _ r1.steps r2.steps r1.evals_in_steps h2
    refine ⟨n, hn.trans ?_, hrun⟩
    have b1 : r1.steps ≤ T₁ a := r1.steps_le_m
    have b2 : r2.steps ≤ T₂ (f a) := r2.steps_le_m
    simp only [T, List.length_map]
    omega
  exact ⟨{
    tm := comp c1.tm c2.tm φ d
    inputAlphabet := c1.inputAlphabet
    outputAlphabet := c2.outputAlphabet }, fun a =>
      ⟨⟨Classical.choose (key a), (Classical.choose_spec (key a)).2⟩,
        (Classical.choose_spec (key a)).1⟩⟩

/-- Run the first machine on the first component while preserving the second
component. The second component and the actual first output are charged by
their lengths, not by a total-input surrogate. -/
theorem computableWithinG_first {α β A B C : Type}
    [Fintype A] [Fintype B] [Fintype C]
    [Inhabited A] [Inhabited B] [Inhabited C]
    (ea : α → List A) (eb : β → List B) (f : α → β) (T : α → ℕ)
    (h : ComputableWithinG ea eb f T) :
    ComputableWithinG
      (fun p : α × List C => Gen.gpair (ea p.1, p.2))
      (fun p : β × List C => Gen.gpair (eb p.1, p.2))
      (fun p : α × List C => (f p.1, p.2))
      (fun p => T p.1 + 2 * (ea p.1).length + 2 * p.2.length +
        2 * (eb (f p.1)).length + 5) := by
  classical
  obtain ⟨c, hc⟩ := h
  let e₀ : A → c.tm.Γ c.tm.k₀ := c.inputAlphabet.invFun
  let e₁ : c.tm.Γ c.tm.k₁ → B := c.outputAlphabet
  have key : ∀ p : α × List C, ∃ n,
      n ≤ T p.1 + 2 * (ea p.1).length + 2 * p.2.length +
        2 * (eb (f p.1)).length + 5 ∧
      (flip bind (TM2.step (Gen.firstProg c.tm C e₀ e₁)))^[n]
          (some (initList (Gen.firstM c.tm C e₀ e₁)
            (Gen.gpair (ea p.1, p.2)))) =
        some (haltList (Gen.firstM c.tm C e₀ e₁)
          (Gen.gpair (eb (f p.1), p.2))) := by
    rintro ⟨a, w⟩
    obtain ⟨r⟩ := hc a
    obtain ⟨n, hn, hrun⟩ := Gen.first_run (C := C) e₀ e₁
      (ea a) w _ r.steps r.evals_in_steps
    have hm : (List.map c.outputAlphabet.invFun (eb (f a))).map e₁ = eb (f a) := by
      rw [List.map_map]
      conv_rhs => rw [← List.map_id (eb (f a))]
      exact List.map_congr_left fun y _ => c.outputAlphabet.right_inv y
    rw [hm] at hrun
    simp only [List.length_map] at hn
    have hr : r.steps ≤ T a := r.steps_le_m
    have hbound :
        r.steps + 2 * (ea a).length + 2 * w.length +
            2 * (eb (f a)).length + 5 ≤
          T a + 2 * (ea a).length + 2 * w.length +
            2 * (eb (f a)).length + 5 := by
      omega
    refine ⟨n, ?_, hrun⟩
    simpa using hn.trans hbound
  refine ⟨{
    tm := Gen.firstM c.tm C e₀ e₁
    inputAlphabet := Equiv.refl _
    outputAlphabet := Equiv.refl _ }, fun p => ?_⟩
  exact ⟨⟨Classical.choose (key p), by
    have hm : ∀ (γ : Type) (l : List γ), List.map (Equiv.refl γ).invFun l = l :=
      fun γ l => by simp
    exact (congrArg (fun l =>
        (flip bind (TM2.step (Gen.firstProg c.tm C e₀ e₁)))^[
          Classical.choose (key p)]
          (some (initList (Gen.firstM c.tm C e₀ e₁) l)))
        (hm _ (Gen.gpair (ea p.1, p.2)))).trans
      ((Classical.choose_spec (key p)).2.trans
        (congrArg (fun l => some (haltList (Gen.firstM c.tm C e₀ e₁) l))
          (hm _ (Gen.gpair (eb (f p.1), p.2))).symm))⟩,
    (Classical.choose_spec (key p)).1⟩

/-- Reindex the input objects without changing the machine or the bytes it sees. -/
theorem computableWithinG_reindex {α β δ A B : Type}
    {ea : α → List A} {eb : β → List B} {f : α → β} {T : α → ℕ}
    (h : ComputableWithinG ea eb f T) (r : δ → α) :
    ComputableWithinG (fun d => ea (r d)) eb (fun d => f (r d)) (fun d => T (r d)) := by
  obtain ⟨c, hc⟩ := h
  exact ⟨c, fun d => hc (r d)⟩

/-- Change semantic endpoints when their encoded bytes are pointwise equal. -/
theorem computableWithinG_congr {α β γ A B : Type}
    {ea : α → List A} {eb : β → List B} {ec : γ → List B}
    {f : α → β} {g : α → γ} {T : α → ℕ}
    (h : ComputableWithinG ea eb f T)
    (heq : ∀ a, eb (f a) = ec (g a)) :
    ComputableWithinG ea ec g T := by
  obtain ⟨c, hc⟩ := h
  refine ⟨c, fun a => ?_⟩
  obtain ⟨r⟩ := hc a
  refine ⟨{ steps := r.steps, evals_in_steps := ?_, steps_le_m := r.steps_le_m }⟩
  rw [← heq a]
  exact r.evals_in_steps

/-- Widen an object-dependent budget without changing the machine. -/
theorem computableWithinG_mono {α β A B : Type}
    {ea : α → List A} {eb : β → List B} {f : α → β} {T T' : α → ℕ}
    (h : ComputableWithinG ea eb f T) (hle : ∀ a, T a ≤ T' a) :
    ComputableWithinG ea eb f T' := by
  obtain ⟨c, hc⟩ := h
  refine ⟨c, fun a => ?_⟩
  obtain ⟨r⟩ := hc a
  exact ⟨⟨r.steps, r.evals_in_steps⟩, r.steps_le_m.trans (hle a)⟩

/-- Boolean specialization: object-dependent function composition with exact
intermediate length and transfer cost. -/
theorem computableWithin_comp {α β γ : Type}
    (ea : α → List Bool) (eb : β → List Bool) (ec : γ → List Bool)
    (f : α → β) (g : β → γ) (T₁ : α → ℕ) (T₂ : β → ℕ)
    (h₁ : ComputableWithin ea eb f T₁)
    (h₂ : ComputableWithin eb ec g T₂) :
    ComputableWithin ea ec (fun a => g (f a))
      (fun a => T₁ a + (2 * (eb (f a)).length + 2) + T₂ (f a)) := by
  exact computableWithinG_comp ea eb ec f g T₁ T₂ h₁ h₂

/-- Boolean specialization of object-dependent budget widening. -/
theorem computableWithin_mono {α β : Type}
    {ea : α → List Bool} {eb : β → List Bool} {f : α → β} {T T' : α → ℕ}
    (h : ComputableWithin ea eb f T) (hle : ∀ a, T a ≤ T' a) :
    ComputableWithin ea eb f T' := by
  exact computableWithinG_mono h hle

/-- A computed reduction followed by an object-dependently bounded target
decider decides the preimage with the exact transfer overhead exposed. -/
theorem decidableWithin_preimage {α β : Type}
    (ea : α → List Bool) (eb : β → List Bool)
    (f : α → β) (S : Set β) (T₁ : α → ℕ) (T₂ : β → ℕ)
    (h₁ : ComputableWithin ea eb f T₁)
    (h₂ : DecidableWithin eb S T₂) :
    DecidableWithin ea (f ⁻¹' S)
      (fun a => T₁ a + (2 * (eb (f a)).length + 2) + T₂ (f a)) := by
  obtain ⟨answer, decider, hanswer, htime⟩ := h₂
  obtain ⟨composite, hcomposite⟩ :=
    computableWithin_comp ea eb Computability.encodeBool f answer T₁ T₂ h₁
      ⟨decider, htime⟩
  exact ⟨fun a => answer (f a), composite,
    fun a => hanswer (f a), hcomposite⟩

end PEqualNP.InterfaceAudit

#print axioms PEqualNP.InterfaceAudit.computableWithinG_comp
#print axioms PEqualNP.InterfaceAudit.computableWithinG_first
#print axioms PEqualNP.InterfaceAudit.computableWithinG_mono
#print axioms PEqualNP.InterfaceAudit.computableWithin_comp
#print axioms PEqualNP.InterfaceAudit.decidableWithin_preimage

