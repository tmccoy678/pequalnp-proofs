import PEqualNP.Library.Universal.Strings
import PEqualNP.InterfaceAudit.SIMT2Compatibility.RepairedInterpreterAnatomy

/-!
# Boundary relation for the repaired SIM-T2 interpreter

This file states the exact relation the future concrete phase program must
preserve.  It contains no interpreter transition and makes no running-time
claim.
-/

namespace PEqualNP.InterfaceAudit.SIMT2Compatibility.RepairedRelation

open Turing PEqualNP.Library.Universal
open PEqualNP.InterfaceAudit.SIMT2Compatibility.RepairedAnatomy

def tag (w : List Bool) : List (Bool ⊕ Bool) := w.map Sum.inl

/-- Dynamic program counter and state, followed by fixed stack-role metadata.
All unbounded values live on this stack, not in finite control. -/
def headerState (c : Code) (cfg : Cfg) : List Bool :=
  pairB (encPc cfg.pc)
    (pairB (un cfg.state) (encNs [c.nstk, c.kin, c.kout]))

/-- One canonical concrete representation at a simulated-step boundary.

The code zipper is at its left boundary here; later phase invariants may split
`encP c.prog` between `codeLeft` and `codeRight` while preserving their joined
value. The non-input logical stacks remain in `work`. The logical input stack
is represented separately as a generated decoded prefix `g` and unread raw
tail `x`.
-/
def stacksAtBoundary (c : Code) (cfg : Cfg) (g x : List ℕ) :
    ∀ k : Stack, List (Symbol k)
  | .source => []
  | .codeLeft => []
  | .codeRight => tag (encP c.prog)
  | .header => tag (headerState c cfg)
  | .work => tag (encLL (cfg.stk.set c.kin []))
  | .workTmp => []
  | .generatedInput => tag (encNs g)
  | .unreadInput => encNs x
  | .outputTmp => []
  | .output => []

def boundaryCfg (c : Code) (cfg : Cfg) (g x : List ℕ) :
    anatomyMachine.Cfg :=
  ⟨some .simulateStep, initialControl, stacksAtBoundary c cfg g x⟩

def unreadBits (q : anatomyMachine.Cfg) : List Bool :=
  q.stk .unreadInput

/-- The exact boundary relation. -/
def Related (q : anatomyMachine.Cfg) (c : Code) (cfg : Cfg) : Prop :=
  ∃ g x : List ℕ,
    q = boundaryCfg c cfg g x ∧
    cfg.stk.getD c.kin [] = g ++ x

theorem related_input_split {q : anatomyMachine.Cfg} {c : Code} {cfg : Cfg}
    (h : Related q c cfg) :
    ∃ g x : List ℕ,
      cfg.stk.getD c.kin [] = g ++ x ∧
      q.stk .generatedInput = tag (encNs g) ∧
      unreadBits q = encNs x := by
  rcases h with ⟨g, x, rfl, hsplit⟩
  exact ⟨g, x, hsplit, rfl, rfl⟩

theorem related_raw_conservation {q : anatomyMachine.Cfg} {c : Code} {cfg : Cfg}
    (h : Related q c cfg) :
    ∃ g x : List ℕ,
      cfg.stk.getD c.kin [] = g ++ x ∧
      encNs (cfg.stk.getD c.kin []) = encNs g ++ unreadBits q := by
  rcases related_input_split h with ⟨g, x, hsplit, -, hunread⟩
  refine ⟨g, x, hsplit, ?_⟩
  rw [hsplit, encNs_append, hunread]

theorem init_input_of_valid (c : Code) (input : List ℕ)
    (hkin : c.kin < c.nstk) :
    (c.init input).stk.getD c.kin [] = input := by
  simp [Code.init, List.getD_eq_getElem?_getD, hkin]

/-- A valid public input has a canonical repaired boundary representation with
empty generated prefix and the whole input in the unread raw stack. -/
theorem initial_related (c : Code) (input : List ℕ)
    (hkin : c.kin < c.nstk) :
    Related (boundaryCfg c (c.init input) [] input) c (c.init input) := by
  refine ⟨[], input, rfl, ?_⟩
  simpa using init_input_of_valid c input hkin

/-- If the declared input-stack index is invalid, `Code.init` does not install
the input anywhere. This case must be handled separately by the concrete
machine rather than smuggled through `initial_related`. -/
theorem init_input_of_invalid (c : Code) (input : List ℕ)
    (hkin : c.nstk ≤ c.kin) :
    (c.init input).stk.getD c.kin [] = [] := by
  simp [Code.init, List.getD_eq_getElem?_getD, hkin]

/-! ## Exact raw-Boolean parent interface

The repaired parent starts the fixed machine on `encCode c ++ x` and gives the
logical code the input `x.map Bool.toNat`.  Keeping this suffix raw avoids an
unnecessary whole-input `encNs` transcoding phase and makes the additive
`|x|` term literal.
-/

def stacksAtBoundaryBool (c : Code) (cfg : Cfg) (g : List ℕ)
    (x : List Bool) : ∀ k : Stack, List (Symbol k)
  | .source => x
  | .codeLeft => []
  | .codeRight => tag (encP c.prog)
  | .header => tag (headerState c cfg)
  | .work => tag (encLL (cfg.stk.set c.kin []))
  | .workTmp => []
  | .generatedInput => tag (encNs g)
  | .unreadInput => []
  | .outputTmp => []
  | .output => []

def boundaryCfgBool (c : Code) (cfg : Cfg) (g : List ℕ)
    (x : List Bool) : anatomyMachine.Cfg :=
  ⟨some .simulateStep, initialControl, stacksAtBoundaryBool c cfg g x⟩

/-- Exact boundary relation for the parent's raw Boolean input convention. -/
def RelatedBool (q : anatomyMachine.Cfg) (c : Code) (cfg : Cfg) : Prop :=
  ∃ g : List ℕ, ∃ x : List Bool,
    q = boundaryCfgBool c cfg g x ∧
    cfg.stk.getD c.kin [] = g ++ x.map Bool.toNat

theorem relatedBool_input_split {q : anatomyMachine.Cfg} {c : Code} {cfg : Cfg}
    (h : RelatedBool q c cfg) :
    ∃ g : List ℕ, ∃ x : List Bool,
      cfg.stk.getD c.kin [] = g ++ x.map Bool.toNat ∧
      q.stk .generatedInput = tag (encNs g) ∧
      q.stk .source = x ∧
      q.stk .unreadInput = [] := by
  rcases h with ⟨g, x, rfl, hsplit⟩
  exact ⟨g, x, hsplit, rfl, rfl, rfl⟩

/-- Valid raw input initializes with an empty generated prefix and all of `x`
left unread, exactly matching the parent statement. -/
theorem initial_related_bool (c : Code) (x : List Bool)
    (hkin : c.kin < c.nstk) :
    RelatedBool (boundaryCfgBool c (c.init (x.map Bool.toNat)) [] x)
      c (c.init (x.map Bool.toNat)) := by
  refine ⟨[], x, rfl, ?_⟩
  simpa using init_input_of_valid c (x.map Bool.toNat) hkin

theorem relatedBool_unread_length_le {q : anatomyMachine.Cfg} {c : Code}
    {cfg : Cfg} (h : RelatedBool q c cfg) :
    (q.stk .source).length ≤ (cfg.stk.getD c.kin []).length := by
  rcases relatedBool_input_split h with ⟨g, x, hsplit, -, hunread, -⟩
  rw [hunread, hsplit, List.length_append, List.length_map]
  exact Nat.le_add_left _ _

end PEqualNP.InterfaceAudit.SIMT2Compatibility.RepairedRelation

#print axioms PEqualNP.InterfaceAudit.SIMT2Compatibility.RepairedRelation.initial_related
#print axioms PEqualNP.InterfaceAudit.SIMT2Compatibility.RepairedRelation.init_input_of_invalid
#print axioms PEqualNP.InterfaceAudit.SIMT2Compatibility.RepairedRelation.initial_related_bool
#print axioms PEqualNP.InterfaceAudit.SIMT2Compatibility.RepairedRelation.relatedBool_unread_length_le

