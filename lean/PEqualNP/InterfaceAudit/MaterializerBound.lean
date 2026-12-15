import PEqualNP.InterfaceAudit.ExplicitMaterializer

/-!
# Polynomial envelope for the explicit materializer

The exact machine bound is compressed to one polynomial in
`|x| + k ^ 4 + 1`. The added one makes the envelope uniform at `k = 0` and is
part of the size measure, not a change to the machine or reduction.
-/

namespace PEqualNP.InterfaceAudit.MaterializerBound

open PEqualNP.Library PEqualNP.Library.Machines PEqualNP.Library.Universal
open PEqualNP.CircuitLowerBounds
open PEqualNP.InterfaceAudit
open PEqualNP.InterfaceAudit.ParameterClock
open PEqualNP.InterfaceAudit.ExplicitMaterializer

noncomputable def scale (c : ℕ) : Polynomial ℕ := Polynomial.C c * Polynomial.X

noncomputable def parameterEnvelope (pack finish : Polynomial ℕ) : Polynomial ℕ :=
  Polynomial.C 5 * Polynomial.X ^ 2 + Polynomial.C 24 * Polynomial.X +
    Polynomial.C 15 + pack + finish.comp (scale 2)

noncomputable def clockEnvelope (pack finish : Polynomial ℕ) : Polynomial ℕ :=
  parameterEnvelope pack finish + Polynomial.C 27 * Polynomial.X ^ 4 +
    Polynomial.C 29 * Polynomial.X ^ 2 + Polynomial.C 2 * Polynomial.X +
      Polynomial.C 58

def workSize (x : List Bool) (k : ℕ) : ℕ := x.length + k ^ 4 + 1

noncomputable def materializerEnvelope (seedPoly tabPoly pack finish : Polynomial ℕ) :
    Polynomial ℕ :=
  seedPoly.comp (scale 4) + (clockEnvelope pack finish).comp (scale 4) +
    tabPoly.comp (scale 5) + scale 41

theorem duplicatedTime_eq (n : ℕ) :
    duplicatedTime n = 5 * (2 ^ n) ^ 2 + 18 * n + 11 := by
  have hp : 2 ^ (2 * n) = (2 ^ n) ^ 2 := by
    rw [show 2 * n = n * 2 by omega, pow_mul]
  simp [duplicatedTime, firstTime, PEqualNP.Library.Helpers.dblTime, hp]
  omega

theorem parameterTime_le_envelope (pack finish : Polynomial ℕ) (n : ℕ) :
    parameterTime pack finish n ≤
      (parameterEnvelope pack finish).eval (2 ^ n + n + 1) := by
  let r := 2 ^ n + n + 1
  have hzpos : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by omega)
  have hdup : duplicatedLength n ≤ r := by
    change 2 ^ n + n ≤ r
    dsimp only [r]
    omega
  have hbnd : boundedInputLength n ≤ 2 * r := by
    change 2 * n + 2 ^ n + 1 ≤ 2 * r
    dsimp only [r]
    omega
  have hz : 2 ^ n ≤ r := by
    dsimp only [r]
    omega
  have hz2 : (2 ^ n) ^ 2 ≤ r ^ 2 := Nat.pow_le_pow_left hz 2
  have hp := eval_mono pack hdup
  have hf := eval_mono finish hbnd
  rw [parameterTime]
  rw [duplicatedTime_eq]
  simp only [parameterEnvelope, scale, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow, Polynomial.eval_comp]
  dsimp only [r] at hp hf hz2 ⊢
  omega

theorem outputTime_le_envelope (pack finish : Polynomial ℕ) (n : ℕ) :
    outputTime pack finish n ≤
      (clockEnvelope pack finish).eval (2 ^ n + n + 1) := by
  let z := 2 ^ n
  let r := z + n + 1
  have hparam := parameterTime_le_envelope pack finish n
  have hz : z ≤ r := by
    dsimp only [z, r]
    omega
  have hz2 : z ^ 2 ≤ r ^ 2 := Nat.pow_le_pow_left hz 2
  have hz4 : z ^ 4 ≤ r ^ 4 := Nat.pow_le_pow_left hz 4
  have hzz : (z ^ 2) ^ 2 ≤ r ^ 4 := by
    calc
      (z ^ 2) ^ 2 = z ^ 4 := by ring
      _ ≤ r ^ 4 := hz4
  change parameterTime pack finish n + (2 * z + 2) + squareTime z +
      (2 * z ^ 2 + 2) + squareTime (z ^ 2) ≤ _
  simp only [clockEnvelope, squareTime, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow]
  dsimp only [z, r] at hparam hz2 hz4 hzz ⊢
  omega

theorem k_le_pow4 (k : ℕ) : k ≤ k ^ 4 := by
  exact Nat.le_pow (a := k) (b := 4) (by omega)

theorem bits_length_le_work (x : List Bool) (k : ℕ) :
    k.bits.length ≤ workSize x k := by
  have hs : k.size ≤ k := Nat.size_le.mpr Nat.lt_two_pow_self
  rw [Nat.size_eq_bits_len]
  have hk4 : k ^ 4 ≤ workSize x k := by
    unfold workSize
    omega
  exact hs.trans ((k_le_pow4 k).trans hk4)

theorem two_pow_bits_length_le (x : List Bool) (k : ℕ) :
    2 ^ k.bits.length ≤ 2 * workSize x k := by
  rw [Nat.size_eq_bits_len]
  by_cases hk : k = 0
  · subst k
    unfold workSize
    simp
    omega
  · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
    have hs : 2 ^ k.size ≤ 2 * k := by
      have hpos : 0 < k.size := Nat.size_pos.mpr hk1
      have hlow : 2 ^ (k.size - 1) ≤ k := Nat.lt_size.mp (by omega)
      calc
        2 ^ k.size = 2 * 2 ^ (k.size - 1) := by
          rw [← pow_succ']
          congr 1
          omega
        _ ≤ 2 * k := Nat.mul_le_mul_left 2 hlow
    have hk4 : k ^ 4 ≤ workSize x k := by
      unfold workSize
      omega
    exact hs.trans (Nat.mul_le_mul_left 2 ((k_le_pow4 k).trans hk4))

theorem radix_le_four_work (x : List Bool) (k : ℕ) :
    2 ^ k.bits.length + k.bits.length + 1 ≤ 4 * workSize x k := by
  have hpow := two_pow_bits_length_le x k
  have hbits := bits_length_le_work x k
  have hone : 1 ≤ workSize x k := by simp [workSize]
  omega

theorem public_length_le (x : List Bool) (k : ℕ) :
    (Red.EA (x, k)).length ≤ 4 * workSize x k := by
  have hbits := bits_length_le_work x k
  have hx : x.length ≤ workSize x k := by
    unfold workSize
    omega
  have hone : 1 ≤ workSize x k := by simp [workSize]
  rw [Red.EA, List.length_append, Red.encodeNat_length, ← Nat.size_eq_bits_len]
  change 2 * k.bits.length + 1 + x.length ≤ 4 * workSize x k
  omega

theorem seed_pair_length_le (x : List Bool) (k : ℕ) :
    (pairEncoding (seed (Red.EA (x, k)))).length ≤ 5 * workSize x k := by
  rw [seed_encoded]
  simp only [pairEncoding, PEqualNP.Library.Machines.Gen.gpair,
    List.length_append, List.length_map, pairB_length]
  have hbits := bits_length_le_work x k
  have hx : x.length ≤ workSize x k := by
    unfold workSize
    omega
  have hone : 1 ≤ workSize x k := by simp [workSize]
  omega

theorem argument_length_le (x : List Bool) (k : ℕ) :
    (pairB k.bits x).length ≤ 4 * workSize x k := by
  rw [pairB_length]
  have hbits := bits_length_le_work x k
  have hx : x.length ≤ workSize x k := by
    unfold workSize
    omega
  have hone : 1 ≤ workSize x k := by simp [workSize]
  omega

theorem clock_pair_length_le (x : List Bool) (k : ℕ) :
    (pairEncoding (clockPair (seed (Red.EA (x, k))))).length ≤
      5 * workSize x k := by
  rw [seed_encoded]
  simp only [clockPair, pairEncoding, PEqualNP.Library.Machines.Gen.gpair,
    List.length_append, List.length_map, outputClock_bits_length]
  have harg := argument_length_le x k
  have hk4 : k ^ 4 ≤ workSize x k := by
    unfold workSize
    omega
  omega

theorem materializeTime_le_envelope
    (seedPoly tabPoly pack finish : Polynomial ℕ) (x : List Bool) (k : ℕ) :
    materializeTime seedPoly tabPoly pack finish (x, k) ≤
      (materializerEnvelope seedPoly tabPoly pack finish).eval (workSize x k) := by
  let W := workSize x k
  have hW : 1 ≤ W := by simp [W, workSize]
  have hpublic : (Red.EA (x, k)).length ≤ 4 * W := by
    simpa only [W] using public_length_le x k
  have hseedLen : (pairEncoding (seed (Red.EA (x, k)))).length ≤ 5 * W := by
    simpa only [W] using seed_pair_length_le x k
  have hargLen : (pairB k.bits x).length ≤ 4 * W := by
    simpa only [W] using argument_length_le x k
  have hclockLen : (pairEncoding (clockPair (seed (Red.EA (x, k))))).length ≤ 5 * W := by
    simpa only [W] using clock_pair_length_le x k
  have hradix : 2 ^ k.bits.length + k.bits.length + 1 ≤ 4 * W := by
    simpa only [W] using radix_le_four_work x k
  have hseedEval := eval_mono seedPoly hpublic
  have hclock0 := outputTime_le_envelope pack finish k.bits.length
  have hclockEval := eval_mono (clockEnvelope pack finish) hradix
  have htabEval := eval_mono tabPoly hclockLen
  have hbits : k.bits.length ≤ W := by
    simpa only [W] using bits_length_le_work x k
  have hk4 : k ^ 4 ≤ W := by
    dsimp only [W, workSize]
    omega
  have hclockWork : outputTime pack finish k.bits.length ≤
      (clockEnvelope pack finish).eval (4 * W) := hclock0.trans hclockEval
  unfold materializeTime
  rw [seed_encoded]
  simp only [clockPairTime, clockPair, outputClock_bits_length]
  rw [seed_encoded] at hseedLen hclockLen htabEval
  simp only [clockPair] at hclockLen htabEval
  calc
    seedPoly.eval (Red.EA (x, k)).length +
          (2 * (pairEncoding (k.bits, pairB k.bits x)).length + 2) +
          (outputTime pack finish k.bits.length + 2 * k.bits.length +
            2 * (pairB k.bits x).length + 2 * k ^ 4 + 5) +
        (2 * (pairEncoding (outputClock k.bits, pairB k.bits x)).length + 2) +
          tabPoly.eval (pairEncoding (outputClock k.bits, pairB k.bits x)).length
        ≤ seedPoly.eval (4 * W) + 12 * W +
            ((clockEnvelope pack finish).eval (4 * W) + 17 * W) +
              12 * W + tabPoly.eval (5 * W) := by
          omega
    _ = (materializerEnvelope seedPoly tabPoly pack finish).eval W := by
      simp [materializerEnvelope, scale, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_X, Polynomial.eval_comp]
      ring

/-- The complete explicit reduction has one polynomial work envelope in the
source length plus the number of output bits. -/
theorem materialize_polynomial :
    ∃ q : Polynomial ℕ,
      ComputableWithin Red.EA Red.EA Red.red
        (fun p => q.eval (workSize p.1 p.2)) := by
  obtain ⟨seedPoly, tabPoly, pack, finish, hmachine⟩ := materialize_within
  let q := materializerEnvelope seedPoly tabPoly pack finish
  refine ⟨q, computableWithin_mono hmachine ?_⟩
  intro p
  exact materializeTime_le_envelope seedPoly tabPoly pack finish p.1 p.2

end PEqualNP.InterfaceAudit.MaterializerBound

#print axioms PEqualNP.InterfaceAudit.MaterializerBound.outputTime_le_envelope
#print axioms PEqualNP.InterfaceAudit.MaterializerBound.materializeTime_le_envelope
#print axioms PEqualNP.InterfaceAudit.MaterializerBound.materialize_polynomial

