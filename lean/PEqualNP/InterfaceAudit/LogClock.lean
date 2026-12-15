import PEqualNP.InterfaceAudit.BoundedUnary

/-!
# Unary base-three logarithm clock

Repeated width-preserving division by three emits one mark while the current
value remains at least three. Running for the input bit width is sufficient;
once the quotient falls below three, every later round is exact rest.
-/

namespace PEqualNP.InterfaceAudit.LogClock

open PEqualNP.Library PEqualNP.Library.Machines
open PEqualNP.Library.Universal
open PEqualNP.InterfaceAudit.BinaryDivision
open PEqualNP.InterfaceAudit.RegenerativeState
open PEqualNP.InterfaceAudit.TernaryDigit
open PEqualNP.InterfaceAudit.BoundedUnary

local notation "CPTs" =>
  ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)

structure LogState where
  current : ℕ
  marks : ℕ
  deriving DecidableEq, Repr

def logStep (s : LogState) : LogState :=
  if 3 ≤ s.current then ⟨s.current / 3, s.marks + 1⟩ else s

def logAt (k c r : ℕ) : LogState := ⟨k / 3 ^ r, c + r⟩

theorem logAt_step (k c r : ℕ) (hactive : r < Nat.log 3 k) :
    logStep (logAt k c r) = logAt k c (r + 1) := by
  have hgate := (lt_log3_iff_active k r).mp hactive
  simp only [logStep, logAt, hgate, ite_true]
  rw [pow_succ, Nat.div_div_eq_div_mul]
  rfl

theorem log_iter_at (k c r : ℕ) (h : r ≤ Nat.log 3 k) :
    logStep^[r] ⟨k, c⟩ = logAt k c r := by
  induction r with
  | zero => simp [logAt]
  | succ r ih =>
    have hr : r ≤ Nat.log 3 k := by omega
    have ha : r < Nat.log 3 k := by omega
    rw [Function.iterate_succ_apply', ih hr, logAt_step k c r ha]

theorem logAt_fixed (k c : ℕ) :
    logStep (logAt k c (Nat.log 3 k)) = logAt k c (Nat.log 3 k) := by
  have hstop : ¬(3 ≤ k / 3 ^ Nat.log 3 k) := by
    intro h
    have hcontra : Nat.log 3 k < Nat.log 3 k :=
      (lt_log3_iff_active k (Nat.log 3 k)).mpr h
    exact (Nat.lt_irrefl _) hcontra
  simp [logStep, logAt, hstop]

theorem log_iter_complete (k c m : ℕ) (h : Nat.log 3 k ≤ m) :
    logStep^[m] ⟨k, c⟩ = logAt k c (Nat.log 3 k) := by
  have hsplit : m - Nat.log 3 k + Nat.log 3 k = m := Nat.sub_add_cancel h
  rw [← hsplit, Function.iterate_add_apply,
    log_iter_at k c (Nat.log 3 k) le_rfl]
  exact Function.iterate_fixed (logAt_fixed k c) _

def logBitsStep (s : CountBits) : CountBits :=
  if 3 ≤ value s.current then ⟨div3 s.current, true :: s.marks⟩ else s

def logLengths (s : CountBits) : LogState := ⟨value s.current, s.marks.length⟩

theorem logBitsStep_lengths (s : CountBits) :
    logLengths (logBitsStep s) = logStep (logLengths s) := by
  by_cases h : 3 ≤ value s.current
  · simp [logBitsStep, logLengths, logStep, h, div3_value]
  · simp [logBitsStep, logLengths, logStep, h]

theorem logBits_iter_lengths (s : CountBits) (m : ℕ) :
    logLengths (logBitsStep^[m] s) = logStep^[m] (logLengths s) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      logBitsStep_lengths, ih]

def logCodeStep (w : List Bool) : List Bool :=
  if encodeCount (decodeCount w) = w then encodeCount (logBitsStep (decodeCount w)) else w

theorem logCodeStep_encode (s : CountBits) :
    logCodeStep (encodeCount s) = encodeCount (logBitsStep s) := by
  simp [logCodeStep]

theorem logCode_iter_encode (s : CountBits) (m : ℕ) :
    logCodeStep^[m] (encodeCount s) = encodeCount (logBitsStep^[m] s) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
      logCodeStep_encode]

theorem logCodeStep_length (w : List Bool) :
    (logCodeStep w).length ≤ w.length + 1 := by
  by_cases hc : encodeCount (decodeCount w) = w
  · simp only [logCodeStep, hc, ite_true]
    calc
      (encodeCount (logBitsStep (decodeCount w))).length ≤
          (encodeCount (decodeCount w)).length + 1 := by
        rw [encodeCount_length, encodeCount_length]
        by_cases h : 3 ≤ value (decodeCount w).current
        · rw [show logBitsStep (decodeCount w) =
              ⟨div3 (decodeCount w).current, true :: (decodeCount w).marks⟩ by
              simp [logBitsStep, h]]
          simp [div3_length]
          omega
        · rw [show logBitsStep (decodeCount w) = decodeCount w by
              simp [logBitsStep, h]]
          omega
      _ = w.length + 1 := by rw [hc]
  · simp [logCodeStep, hc]

theorem cpt_logCodeStep : CPTs logCodeStep := by
  have hcur : CPTs (fun w => (decodeCount w).current) := cpt_unpairB1
  have hmarks : CPTs (fun w => (decodeCount w).marks) := cpt_unpairB2
  have henc : CPTs (fun w => encodeCount (decodeCount w)) := cpt_pairB2 hcur hmarks
  have hcanonical := PEqualNP.Library.SearchHelpers.TwoSat.cpt_eqF henc cpt_id
  have hgate0 := cpt_comp (cpt_pair hcur (cpt_const three))
    PEqualNP.InterfaceAudit.BinaryRound.cpt_takeSub
  have hgate : CPTs (fun w => bflag (decide (3 ≤ value (decodeCount w).current))) :=
    PEqualNP.Library.SearchHelpers.TwoSat.cptG (cpt_bitFlag hgate0) (fun _ => rfl)
  have hdiv : CPTs (fun w => div3 (decodeCount w).current) := cpt_comp hcur cpt_div3
  have hevolved : CPTs (fun w => encodeCount
      ⟨div3 (decodeCount w).current, true :: (decodeCount w).marks⟩) :=
    cpt_pairB2 hdiv (cpt_cons1 true hmarks)
  have hlive : CPTs (fun w => bflag
      (decide (encodeCount (decodeCount w) = w) &&
        decide (3 ≤ value (decodeCount w).current))) :=
    PEqualNP.Library.SearchHelpers.TwoSat.cptG
      (cpt_sel hcanonical (cpt_const []) hgate)
      (fun w => PEqualNP.Library.SearchHelpers.TwoSat.flag_and _ _)
  exact PEqualNP.Library.SearchHelpers.TwoSat.cptG
    (cpt_sel hlive cpt_id hevolved) (fun w => by
      by_cases hc : encodeCount (decodeCount w) = w
      · by_cases hg : 3 ≤ value (decodeCount w).current
        · simp [logCodeStep, logBitsStep, hc, hg, sel, bflag]
        · simp [logCodeStep, logBitsStep, hc, hg, sel, bflag]
      · simp [logCodeStep, hc, sel, bflag])

def logClockCode (k : List Bool) : List Bool :=
  logCodeStep^[k.length] (encodeCount ⟨k, []⟩)

def logClockBits (k : List Bool) : List Bool := (decodeCount (logClockCode k)).marks

theorem value_bits_length_le (w : List Bool) : (value w).bits.length ≤ w.length := by
  rw [Nat.size_eq_bits_len]
  exact Nat.size_le.2 (BinarySubtract.value_lt_pow_length w)

theorem logClockBits_length (k : List Bool) :
    (logClockBits k).length = Nat.log 3 (value k) := by
  unfold logClockBits logClockCode
  rw [logCode_iter_encode, decode_encodeCount]
  have hlen : Nat.log 3 (value k) ≤ k.length := by
    by_cases hz : value k = 0
    · simp [hz]
    · have hpos : 0 < value k := Nat.pos_of_ne_zero hz
      have hlt := log3_lt_bits_length (value k) hpos
      exact (Nat.le_trans (Nat.le_of_lt hlt) (value_bits_length_le k))
  have h := logBits_iter_lengths ⟨k, []⟩ k.length
  change logLengths (logBitsStep^[k.length] ⟨k, []⟩) =
    logStep^[k.length] ⟨value k, 0⟩ at h
  rw [log_iter_complete (value k) 0 k.length hlen] at h
  simpa [logLengths, logAt] using congrArg LogState.marks h

theorem cpt_logClockBits : CPTs logClockBits := by
  have hinit : CPTs (fun k => encodeCount ⟨k, []⟩) :=
    cpt_pairB2 cpt_id (cpt_const [])
  have hrun : CPTs logClockCode :=
    cpt_iterGrow cpt_logCodeStep 1 logCodeStep_length cpt_id hinit
  exact PEqualNP.Library.SearchHelpers.TwoSat.cptG
    (cpt_comp hrun cpt_unpairB2) (fun _ => rfl)

end PEqualNP.InterfaceAudit.LogClock

#print axioms PEqualNP.InterfaceAudit.LogClock.log_iter_complete
#print axioms PEqualNP.InterfaceAudit.LogClock.logClockBits_length
#print axioms PEqualNP.InterfaceAudit.LogClock.cpt_logClockBits

