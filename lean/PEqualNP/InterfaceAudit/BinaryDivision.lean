import PEqualNP.Defs.CircuitLowerBounds

/-!
# Binary long division

This file gives the semantic core of a bit-length-sensitive natural-number
division machine. Input and output digits are least-significant first, matching
`Nat.bits`; the fold itself consumes digits most-significant first.
-/

namespace PEqualNP.InterfaceAudit.BinaryDivision

/-- Value of a little-endian bit string. -/
def value (w : List Bool) : ℕ := w.foldr Nat.bit 0

theorem value_bits (n : ℕ) : value n.bits = n := by
  induction n using Nat.binaryRec' with
  | zero => simp [value]
  | bit b n h ih =>
    rw [Nat.bits_append_bit _ _ h]
    change Nat.bit b (value n.bits) = Nat.bit b n
    rw [ih]

/-- Quotient/remainder state after reading a most-significant-first prefix. -/
structure QR where
  q : ℕ
  r : ℕ
  deriving DecidableEq, Repr

/-- Consume one new low bit after an already-read prefix. -/
def step (k : ℕ) (s : QR) (b : Bool) : QR :=
  let r2 := 2 * s.r + if b then 1 else 0
  if k ≤ r2 then ⟨2 * s.q + 1, r2 - k⟩ else ⟨2 * s.q, r2⟩

/-- Numeric value of one prefix extension. -/
def push (a : ℕ) (b : Bool) : ℕ := 2 * a + if b then 1 else 0

theorem step_spec (k a : ℕ) (_hk : 0 < k) (s : QR)
    (hs : s.r + k * s.q = a ∧ s.r < k) (b : Bool) :
    let s' := step k s b
    s'.r + k * s'.q = push a b ∧ s'.r < k := by
  rcases hs with ⟨hval, hr⟩
  cases b <;> simp only [step, push, Bool.false_eq_true, ite_false, ite_true]
  · split_ifs with hge
    · simp only
      have hr2 : 2 * s.r < 2 * k := by omega
      have hsub : 2 * s.r - k + k = 2 * s.r := Nat.sub_add_cancel hge
      have hmul : k * (2 * s.q + 1) = 2 * (k * s.q) + k := by ring
      constructor <;> omega
    · simp only
      have hmul : k * (2 * s.q) = 2 * (k * s.q) := by ring
      constructor <;> omega
  · split_ifs with hge
    · simp only
      have hr2 : 2 * s.r + 1 < 2 * k := by omega
      have hsub : 2 * s.r + 1 - k + k = 2 * s.r + 1 := Nat.sub_add_cancel hge
      have hmul : k * (2 * s.q + 1) = 2 * (k * s.q) + k := by ring
      constructor <;> omega
    · simp only
      have hmul : k * (2 * s.q) = 2 * (k * s.q) := by ring
      constructor <;> omega

/-- Fold a most-significant-first bit string into its exact quotient and remainder. -/
def divModMSB (k : ℕ) (w : List Bool) : QR := w.foldl (step k) ⟨0, 0⟩

/-- Value of a most-significant-first bit string. -/
def valueMSB (w : List Bool) : ℕ := w.foldl push 0

theorem divModMSB_spec (k : ℕ) (hk : 0 < k) (w : List Bool) :
    let s := divModMSB k w
    s.r + k * s.q = valueMSB w ∧ s.r < k := by
  induction w using List.reverseRecOn with
  | nil => simp [divModMSB, valueMSB, hk]
  | append_singleton w b ih =>
    simp only [divModMSB, valueMSB, List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact step_spec k (valueMSB w) hk (divModMSB k w) ih b

theorem valueMSB_reverse (w : List Bool) : valueMSB w.reverse = value w := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [List.reverse_cons, valueMSB, List.foldl_append, List.foldl_cons, List.foldl_nil]
    change push (valueMSB w.reverse) b = Nat.bit b (value w)
    rw [ih]
    cases b <;> simp [push, Nat.bit]

/-- Binary long division, returning little-endian quotient and remainder bits. -/
def divModBits (x k : List Bool) : List Bool × List Bool :=
  let s := divModMSB (value k) x.reverse
  (s.q.bits, s.r.bits)

theorem divModBits_spec (x k : List Bool) (hk : 0 < value k) :
    value (divModBits x k).1 = value x / value k ∧
      value (divModBits x k).2 = value x % value k := by
  let s := divModMSB (value k) x.reverse
  have hs := divModMSB_spec (value k) hk x.reverse
  rw [valueMSB_reverse] at hs
  have hqr : value x / value k = (divModMSB (value k) x.reverse).q ∧
      value x % value k = (divModMSB (value k) x.reverse).r :=
    (Nat.div_mod_unique hk).2 ⟨hs.1, hs.2⟩
  simp only [divModBits, value_bits]
  exact ⟨hqr.1.symm, hqr.2.symm⟩

end PEqualNP.InterfaceAudit.BinaryDivision

#print axioms PEqualNP.InterfaceAudit.BinaryDivision.step_spec
#print axioms PEqualNP.InterfaceAudit.BinaryDivision.divModMSB_spec
#print axioms PEqualNP.InterfaceAudit.BinaryDivision.divModBits_spec

