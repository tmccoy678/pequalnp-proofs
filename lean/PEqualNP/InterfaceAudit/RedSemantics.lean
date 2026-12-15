import PEqualNP.Defs.CircuitLowerBounds
import Mathlib.Data.Nat.Log

/-!
# Parameter-preserving reduction semantics

The explicit reduction is the exact bounded tabulation of `redBit`. This
separates the combinatorial meaning of one output position from the cost of
materializing all `k ^ 4` positions and gives the TM2 construction a precise
semantic target.
-/

namespace PEqualNP.InterfaceAudit.Red

open PEqualNP.CircuitLowerBounds

def EA : List Bool × ℕ → List Bool :=
  fun p => PEqualNP.CircuitLowerBounds.encodeNat p.2 ++ p.1

def blk (_L a t : ℕ) : ℕ := (a / 3 ^ t) % 3

theorem encodeNat_length (m : ℕ) : (encodeNat m).length = 2 * m.size + 1 := by
  have h : ∀ l : List Bool, (l.flatMap fun b => [true, b]).length = 2 * l.length := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih => simp [List.flatMap_cons, ih]; omega
  rw [encodeNat, List.length_append, h, Nat.size_eq_bits_len]
  simp

def vld (p : List Bool × ℕ) (L i a : ℕ) : Prop :=
  let n := Nat.sqrt p.1.length
  ∀ t s : ℕ, t < L → s < L →
    p.1.getD ((i * L + t) * n + (i * L + s)) false = true →
      blk L a t ≠ blk L a s

/-- The same predicate with its finite domain visible to computation. -/
def vldFin (p : List Bool × ℕ) (L i a : ℕ) : Prop :=
  let n := Nat.sqrt p.1.length
  ∀ t s : Fin L,
    p.1.getD ((i * L + t.val) * n + (i * L + s.val)) false = true →
      blk L a t.val ≠ blk L a s.val

instance vldFin_decidable (p : List Bool × ℕ) (L i a : ℕ) : Decidable (vldFin p L i a) := by
  unfold vldFin
  infer_instance

theorem vldFin_iff_vld (p : List Bool × ℕ) (L i a : ℕ) :
    vldFin p L i a ↔ vld p L i a := by
  constructor
  · intro h t s ht hs hedge
    exact h ⟨t, ht⟩ ⟨s, hs⟩ hedge
  · intro h t s hedge
    exact h t.val s.val t.isLt s.isLt hedge

/-- Cross-block compatibility in the bounded-natural form of the reduction. -/
def cross (p : List Bool × ℕ) (L n i a j b : ℕ) : Prop :=
  ∀ t s : ℕ, t < L → s < L →
    p.1.getD ((i * L + t) * n + (j * L + s)) false = true →
      blk L a t ≠ blk L b s

/-- Cross-block compatibility with its finite domain visible to computation. -/
def crossFin (p : List Bool × ℕ) (L n i a j b : ℕ) : Prop :=
  ∀ t s : Fin L,
    p.1.getD ((i * L + t.val) * n + (j * L + s.val)) false = true →
      blk L a t.val ≠ blk L b s.val

instance crossFin_decidable (p : List Bool × ℕ) (L n i a j b : ℕ) :
    Decidable (crossFin p L n i a j b) := by
  unfold crossFin
  infer_instance

theorem crossFin_iff_cross (p : List Bool × ℕ) (L n i a j b : ℕ) :
    crossFin p L n i a j b ↔ cross p L n i a j b := by
  constructor
  · intro h t s ht hs hedge
    exact h ⟨t, ht⟩ ⟨s, hs⟩ hedge
  · intro h t s hedge
    exact h t.val s.val t.isLt s.isLt hedge

/-- One indexed output bit of the reduction. -/
def redBit (p : List Bool × ℕ) (idx : ℕ) : Bool :=
  let k := p.2
  let n := Nat.sqrt p.1.length
  let L := Nat.log 3 k
  let u := idx / (k * k)
  let v := idx % (k * k)
  let i := u / k
  let a := u % k
  let j := v / k
  let b := v % k
  decide (vldFin p L i a ∧ vldFin p L j b ∧
    (i = j ∨ crossFin p L n i a j b))

theorem redBit_zero (x : List Bool) (idx : ℕ) : redBit (x, 0) idx = true := by
  simp [redBit, vldFin]

/-- The bounded-natural expression used in the public closest-check transcript. -/
noncomputable def redBitHub (p : List Bool × ℕ) (idx : ℕ) : Bool :=
  let k := p.2
  let n := Nat.sqrt p.1.length
  let L := Nat.log 3 k
  let u := idx / (k * k)
  let v := idx % (k * k)
  let i := u / k
  let a := u % k
  let j := v / k
  let b := v % k
  by classical exact decide (vld p L i a ∧ vld p L j b ∧
    (i = j ∨ cross p L n i a j b))

theorem redBit_eq_hub (p : List Bool × ℕ) (idx : ℕ) :
    redBit p idx = redBitHub p idx := by
  classical
  let k := p.2
  let n := Nat.sqrt p.1.length
  let L := Nat.log 3 k
  let u := idx / (k * k)
  let v := idx % (k * k)
  let i := u / k
  let a := u % k
  let j := v / k
  let b := v % k
  let P := vldFin p L i a ∧ vldFin p L j b ∧ (i = j ∨ crossFin p L n i a j b)
  let Q := vld p L i a ∧ vld p L j b ∧ (i = j ∨ cross p L n i a j b)
  have hPQ : P ↔ Q := by
    simp only [P, Q, vldFin_iff_vld, crossFin_iff_cross]
  change decide P = decide Q
  by_cases hP : P
  · have hQ : Q := hPQ.mp hP
    simp [hP, hQ]
  · have hQ : ¬ Q := fun h => hP (hPQ.mpr h)
    simp [hP, hQ]

/-- A self-delimiting binary query for one reduction bit: parameter, index, then source data. -/
def encodeRedBitQuery (q : (List Bool × ℕ) × ℕ) : List Bool :=
  encodeNat q.1.2 ++ encodeNat q.2 ++ q.1.1

theorem encodeRedBitQuery_length (q : (List Bool × ℕ) × ℕ) :
    (encodeRedBitQuery q).length =
      2 * q.1.2.size + 2 * q.2.size + q.1.1.length + 2 := by
  simp [encodeRedBitQuery, encodeNat_length]
  omega

/-- The semantic query answered by the succinct transporter. -/
def redBitQuery (q : (List Bool × ℕ) × ℕ) : Bool := redBit q.1 q.2

/-- The explicit reduction is the bounded tabulation of `redBit`. -/
def red (p : List Bool × ℕ) : List Bool × ℕ :=
  let k := p.2
  (List.ofFn (fun idx : Fin (k * k * (k * k)) => redBit p idx.val), k)

theorem red_data_eq_tabulate (p : List Bool × ℕ) :
    (red p).1 = List.ofFn (fun idx : Fin (p.2 * p.2 * (p.2 * p.2)) =>
      redBit p idx.val) := by
  rfl

theorem redBit_lt (p : List Bool × ℕ) (idx : Fin (p.2 * p.2 * (p.2 * p.2))) :
    (red p).1[idx.val]'(by simp [red]) = redBit p idx.val := by
  simp [red]

theorem red_parameter (p : List Bool × ℕ) : (red p).2 = p.2 := by
  rfl

theorem red_length (p : List Bool × ℕ) :
    (red p).1.length = p.2 * p.2 * (p.2 * p.2) := by
  simp [red, List.length_ofFn]

end PEqualNP.InterfaceAudit.Red

#print axioms PEqualNP.InterfaceAudit.Red.vldFin_iff_vld
#print axioms PEqualNP.InterfaceAudit.Red.crossFin_iff_cross
#print axioms PEqualNP.InterfaceAudit.Red.redBit_eq_hub
#print axioms PEqualNP.InterfaceAudit.Red.redBit_zero
#print axioms PEqualNP.InterfaceAudit.Red.red_data_eq_tabulate
#print axioms PEqualNP.InterfaceAudit.Red.red_length

