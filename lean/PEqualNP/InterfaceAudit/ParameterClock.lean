import PEqualNP.InterfaceAudit.RedBitMachine
import PEqualNP.Library.Helpers.ExpDoubling
import PEqualNP.Library.Helpers.FirstTimeGen
import PEqualNP.Library.Machines.SquareClock
import PEqualNP.Library.Machines.ComposeTime

/-!
# Output-sensitive parameter clock

Binary `k` cannot be expanded to `k` unary marks in time polynomial in its bit
length, because the output may be exponential. This module gives the actual
output-sensitive body and keeps its general time bound explicit.
-/

namespace PEqualNP.InterfaceAudit.ParameterClock

open PEqualNP.Library PEqualNP.Library.Machines PEqualNP.Library.Universal
open PEqualNP.InterfaceAudit.BinaryDivision
open PEqualNP.InterfaceAudit.BinarySubtract
open PEqualNP.InterfaceAudit.BoundedUnary

local notation "CPTs" =>
  ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)

def expBudget (k : List Bool) : List Bool :=
  List.replicate (2 ^ k.length) true

def boundedInput (k : List Bool) : List Bool :=
  pairB k (expBudget k)

def parameterClock (k : List Bool) : List Bool :=
  (decodeCount (boundedUnaryCode (boundedInput k))).marks

def outputClock (k : List Bool) : List Bool :=
  mulU (mulU (parameterClock k) (parameterClock k))
    (mulU (parameterClock k) (parameterClock k))

theorem expBudget_length (k : List Bool) : (expBudget k).length = 2 ^ k.length := by
  simp [expBudget]

theorem parameterClock_length (k : List Bool) :
    (parameterClock k).length = value k := by
  have h := boundedUnary_lengths k (expBudget k)
  have hlt : value k < 2 ^ k.length := value_lt_pow_length k
  simp only [parameterClock, boundedInput] at h ⊢
  rw [h.2, expBudget_length, Nat.min_eq_left hlt.le]

theorem parameterClock_bits_length (k : ℕ) :
    (parameterClock k.bits).length = k := by
  rw [parameterClock_length, value_bits]

theorem outputClock_length (k : List Bool) :
    (outputClock k).length = (value k) ^ 4 := by
  simp [outputClock, mulU, parameterClock_length]
  ring

theorem outputClock_bits_length (k : ℕ) :
    (outputClock k.bits).length = k ^ 4 := by
  rw [outputClock_length, value_bits]

def firstTime (n : ℕ) : ℕ :=
  PEqualNP.Library.Helpers.dblTime n + 2 * n + 2 * 2 ^ n + 5

theorem firstTime_mono : Monotone firstTime := by
  intro a b hab
  have hp : 2 ^ a ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) hab
  have hd := PEqualNP.Library.Helpers.dblTime_mono hab
  unfold firstTime
  omega

def duplicatedTime (n : ℕ) : ℕ :=
  (4 * n + 4) + (2 * (2 * n) + 2) + firstTime (2 * n)

def duplicatedLength (n : ℕ) : ℕ := 2 ^ n + n

def boundedInputLength (n : ℕ) : ℕ := 2 * n + 2 ^ n + 1

theorem duplicatedTime_mono : Monotone duplicatedTime := by
  intro a b hab
  have hf := firstTime_mono (Nat.mul_le_mul_left 2 hab)
  unfold duplicatedTime
  omega

theorem duplicatedLength_mono : Monotone duplicatedLength := by
  intro a b hab
  have hp : 2 ^ a ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) hab
  unfold duplicatedLength
  omega

theorem boundedInputLength_mono : Monotone boundedInputLength := by
  intro a b hab
  have hp : 2 ^ a ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) hab
  unfold boundedInputLength
  omega

def parameterTime (pack finish : Polynomial ℕ) (n : ℕ) : ℕ :=
  let packed := duplicatedTime n + (2 * duplicatedLength n + 2) +
    pack.eval (duplicatedLength n)
  packed + (2 * boundedInputLength n + 2) + finish.eval (boundedInputLength n)

theorem parameterTime_mono (pack finish : Polynomial ℕ) :
    Monotone (parameterTime pack finish) := by
  intro a b hab
  have hd := duplicatedTime_mono hab
  have hl := duplicatedLength_mono hab
  have hb := boundedInputLength_mono hab
  have hp := eval_mono pack hl
  have hf := eval_mono finish hb
  change duplicatedTime a + (2 * duplicatedLength a + 2) +
      pack.eval (duplicatedLength a) + (2 * boundedInputLength a + 2) +
        finish.eval (boundedInputLength a) ≤
    duplicatedTime b + (2 * duplicatedLength b + 2) +
      pack.eval (duplicatedLength b) + (2 * boundedInputLength b + 2) +
        finish.eval (boundedInputLength b)
  omega

theorem parameterClock_time :
    ∃ pack finish : Polynomial ℕ,
      ComputableInTime (fun x : List Bool => x) (fun x : List Bool => x)
        parameterClock (parameterTime pack finish) := by
  have hfirst := PEqualNP.Library.Helpers.first_time expBudget
    PEqualNP.Library.Helpers.dblTime (fun n => 2 ^ n)
    PEqualNP.Library.Helpers.dblTime_mono
    (fun _ _ h => Nat.pow_le_pow_right (by omega) h)
    (fun k => by simp [expBudget]) PEqualNP.Library.Helpers.dbl_time
  have hdup := PEqualNP.Library.Machines.dup_time
  have h12 := comp_time (fun x : List Bool => x) encodePair encodePair
    (fun k : List Bool => (k, k))
    (fun p : List Bool × List Bool => (expBudget p.1, p.2))
    (fun n => 4 * n + 4) firstTime (fun n => 2 * n)
    hdup hfirst firstTime_mono (fun k => by simp [encodePair, two_mul])
  have h12' : ComputableInTime (fun x : List Bool => x) encodePair
      (fun k : List Bool => (expBudget k, k)) duplicatedTime := by
    change ComputableInTime (fun x : List Bool => x) encodePair
      (fun k : List Bool => (expBudget k, k))
      (fun n => (4 * n + 4) + (2 * (2 * n) + 2) +
        (PEqualNP.Library.Helpers.dblTime (2 * n) +
          2 * (2 * n) + 2 * 2 ^ (2 * n) + 5))
    exact h12
  have hpackCPT : ComputableInPolyTime encodePair (fun x : List Bool => x)
      (fun p : List Bool × List Bool => pairB p.2 p.1) :=
    cpt_comp cpt_swap cpt_pairB
  obtain ⟨pack, hpack⟩ := time_of_polyTime hpackCPT
  have hpackMono : Monotone (fun n => pack.eval n) :=
    fun _ _ h => eval_mono pack h
  have hbounded : ComputableInTime (fun x : List Bool => x) (fun x : List Bool => x)
      boundedInput (fun n => duplicatedTime n + (2 * duplicatedLength n + 2) +
        pack.eval (duplicatedLength n)) := by
    have h := comp_time (fun x : List Bool => x) encodePair
      (fun x : List Bool => x)
      (fun k : List Bool => (expBudget k, k))
      (fun p : List Bool × List Bool => pairB p.2 p.1)
      duplicatedTime (fun n => pack.eval n) duplicatedLength
      h12' hpack hpackMono
      (fun k => by simp [encodePair, expBudget, duplicatedLength])
    change ComputableInTime (fun x : List Bool => x) (fun x : List Bool => x)
      (fun a => pairB a (expBudget a))
      (fun n => duplicatedTime n + (2 * duplicatedLength n + 2) +
        pack.eval (duplicatedLength n))
    exact h
  have hfinishCPT : CPTs (fun z => (decodeCount (boundedUnaryCode z)).marks) :=
    cpt_unpairB2_1 cpt_boundedUnaryCode
  obtain ⟨finish, hfinish⟩ := time_of_polyTime hfinishCPT
  have hfinishMono : Monotone (fun n => finish.eval n) :=
    fun _ _ h => eval_mono finish h
  refine ⟨pack, finish, ?_⟩
  have h := comp_time (fun x : List Bool => x) (fun x : List Bool => x)
    (fun x : List Bool => x) boundedInput
    (fun z => (decodeCount (boundedUnaryCode z)).marks)
    (fun n => duplicatedTime n + (2 * duplicatedLength n + 2) +
      pack.eval (duplicatedLength n))
    (fun n => finish.eval n) boundedInputLength
    hbounded hfinish hfinishMono
    (fun k => by simp [boundedInput, pairB_length, expBudget, boundedInputLength])
  change ComputableInTime (fun x : List Bool => x) (fun x : List Bool => x)
    (fun a => (decodeCount (boundedUnaryCode (boundedInput a))).marks)
    (fun n =>
      (duplicatedTime n + (2 * duplicatedLength n + 2) +
          pack.eval (duplicatedLength n)) +
        (2 * boundedInputLength n + 2) +
          finish.eval (boundedInputLength n))
  exact h

def squareClock (w : List Bool) : List Bool :=
  List.replicate (w.length ^ 2) true

def squareTime (n : ℕ) : ℕ := 27 * n ^ 2 + 27

theorem squareTime_mono : Monotone squareTime := by
  intro a b hab
  have hp := Nat.pow_le_pow_left hab 2
  unfold squareTime
  omega

def firstSquareLength (n : ℕ) : ℕ := (2 ^ n) ^ 2

theorem firstSquareLength_mono : Monotone firstSquareLength := by
  intro a b hab
  have hp : 2 ^ a ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) hab
  exact Nat.pow_le_pow_left hp 2

def outputTime (pack finish : Polynomial ℕ) (n : ℕ) : ℕ :=
  parameterTime pack finish n + (2 * 2 ^ n + 2) + squareTime (2 ^ n) +
    (2 * firstSquareLength n + 2) + squareTime (firstSquareLength n)

theorem outputTime_mono (pack finish : Polynomial ℕ) :
    Monotone (outputTime pack finish) := by
  intro a b hab
  have ht := parameterTime_mono pack finish hab
  have hp : 2 ^ a ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) hab
  have hs := squareTime_mono hp
  have hl := firstSquareLength_mono hab
  have hs2 := squareTime_mono hl
  unfold outputTime
  omega

private theorem time_congr {f g : List Bool → List Bool} {t : ℕ → ℕ}
    (h : ComputableInTime (fun x : List Bool => x) (fun x : List Bool => x) f t)
    (e : ∀ x, f x = g x) :
    ComputableInTime (fun x : List Bool => x) (fun x : List Bool => x) g t := by
  obtain rfl : f = g := funext e
  exact h

theorem outputClock_eq_squares (k : List Bool) :
    outputClock k = squareClock (squareClock (parameterClock k)) := by
  simp [outputClock, squareClock, mulU, un]
  ring

theorem outputClock_time :
    ∃ pack finish : Polynomial ℕ,
      ComputableInTime (fun x : List Bool => x) (fun x : List Bool => x)
        outputClock (outputTime pack finish) := by
  obtain ⟨pack, finish, hparam⟩ := parameterClock_time
  have hsquare : ComputableInTime (fun x : List Bool => x) (fun x : List Bool => x)
      squareClock squareTime := by
    exact PEqualNP.Library.Machines.square_time
  have hparamLen : ∀ k : List Bool, (parameterClock k).length ≤ 2 ^ k.length := by
    intro k
    rw [parameterClock_length]
    exact (value_lt_pow_length k).le
  have hfirst := comp_time (fun x : List Bool => x) (fun x : List Bool => x)
    (fun x : List Bool => x) parameterClock squareClock
    (parameterTime pack finish) squareTime (fun n => 2 ^ n)
    hparam hsquare squareTime_mono hparamLen
  have hfirstLen : ∀ k : List Bool,
      (squareClock (parameterClock k)).length ≤ firstSquareLength k.length := by
    intro k
    simp only [squareClock, List.length_replicate, firstSquareLength]
    exact Nat.pow_le_pow_left (hparamLen k) 2
  have hsecond := comp_time (fun x : List Bool => x) (fun x : List Bool => x)
    (fun x : List Bool => x) (fun k => squareClock (parameterClock k)) squareClock
    (fun n => parameterTime pack finish n + (2 * 2 ^ n + 2) + squareTime (2 ^ n))
    squareTime firstSquareLength hfirst hsquare squareTime_mono hfirstLen
  have hsecond' : ComputableInTime (fun x : List Bool => x) (fun x : List Bool => x)
      (fun k => squareClock (squareClock (parameterClock k)))
      (outputTime pack finish) := by
    change ComputableInTime (fun x : List Bool => x) (fun x : List Bool => x)
      (fun k => squareClock (squareClock (parameterClock k)))
      (fun n =>
        parameterTime pack finish n + (2 * 2 ^ n + 2) + squareTime (2 ^ n) +
          (2 * firstSquareLength n + 2) + squareTime (firstSquareLength n))
    exact hsecond
  refine ⟨pack, finish, ?_⟩
  exact time_congr hsecond' (fun k => (outputClock_eq_squares k).symm)

end PEqualNP.InterfaceAudit.ParameterClock

#print axioms PEqualNP.InterfaceAudit.ParameterClock.parameterClock_length
#print axioms PEqualNP.InterfaceAudit.ParameterClock.outputClock_length
#print axioms PEqualNP.InterfaceAudit.ParameterClock.parameterClock_time
#print axioms PEqualNP.InterfaceAudit.ParameterClock.outputClock_time

