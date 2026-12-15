import PEqualNP.InterfaceAudit.WidthReturn
import PEqualNP.Library.Universal.SStepCPT
import PEqualNP.Library.Universal.Padding
import PEqualNP.Library.SearchHelpers.TwoSatCPT

/-!
# Regenerative binary-division state

The state is one self-delimiting string:

`pairB divisor (pairB remainder (pairB remainingInput quotientLE))`.

Remaining input is high-bit first. Remainder and quotient are little-endian.
One valid step consumes the next input bit, performs one certified binary round,
returns the remainder to divisor width, and prepends the new quotient bit.
Malformed states are returned unchanged.
-/

namespace PEqualNP.InterfaceAudit.RegenerativeState

open PEqualNP.Library PEqualNP.Library.Machines
open PEqualNP.Library.Universal
open PEqualNP.MetaComplexity.Helpers.Machines
open PEqualNP.InterfaceAudit.BinaryDivision
open PEqualNP.InterfaceAudit.BinaryRound
open PEqualNP.InterfaceAudit.WidthReturn

local notation "CPTs" =>
  ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)

structure State where
  divisor : List Bool
  remainder : List Bool
  inputMSB : List Bool
  quotientLE : List Bool
  deriving DecidableEq, Repr

def encode (s : State) : List Bool :=
  pairB s.divisor (pairB s.remainder (pairB s.inputMSB s.quotientLE))

def decode (w : List Bool) : State :=
  let a := unpairB w
  let b := unpairB a.2
  let c := unpairB b.2
  ⟨a.1, b.1, c.1, c.2⟩

@[simp] theorem decode_encode (s : State) : decode (encode s) = s := by
  simp [decode, encode, unpairB_pairB]

def positiveBits (w : List Bool) : Bool := w.any id

theorem positiveBits_iff (w : List Bool) : positiveBits w = true ↔ 0 < value w := by
  induction w with
  | nil => simp [positiveBits, value]
  | cons b w ih =>
    cases b
    · change positiveBits w = true ↔ 0 < 2 * value w
      rw [ih]
      omega
    · simp [positiveBits, value, Nat.bit]

def live (w : List Bool) : Bool :=
  let s := decode w
  decide (encode s = w) && positiveBits s.divisor && !s.inputMSB.isEmpty &&
    decide (s.remainder.length = s.divisor.length)

def temp (s : State) : List Bool := s.inputMSB.headD false :: s.remainder

def evolved (s : State) : State :=
  let rr := round (temp s, s.divisor)
  ⟨s.divisor, dropHigh rr.1, s.inputMSB.tail, rr.2 ++ s.quotientLE⟩

def step (w : List Bool) : List Bool := if live w then encode (evolved (decode w)) else w

theorem live_decode (w : List Bool) (h : live w = true) :
    encode (decode w) = w ∧ positiveBits (decode w).divisor = true ∧
      (decode w).inputMSB ≠ [] ∧
      (decode w).remainder.length = (decode w).divisor.length := by
  simp only [live, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    decide_eq_true_eq] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

theorem temp_value (s : State) :
    value (temp s) = 2 * value s.remainder + if s.inputMSB.headD false then 1 else 0 := by
  cases h : s.inputMSB with
  | nil => simp [temp, value, Nat.bit, h]
  | cons b w => cases b <;> simp [temp, value, Nat.bit, h]

theorem temp_length (s : State) : (temp s).length = s.remainder.length + 1 := by
  rfl

theorem quotient_attach (s : State) :
    (round (temp s, s.divisor)).2 ++ s.quotientLE =
      takeSub (temp s, s.divisor) :: s.quotientLE := by
  rw [round_bit]
  rfl

theorem evolved_shapes (s : State) (hin : s.inputMSB ≠ [])
    (hlen : s.remainder.length = s.divisor.length) :
    (evolved s).remainder.length = s.divisor.length ∧
      (evolved s).inputMSB.length + 1 = s.inputMSB.length ∧
      (evolved s).quotientLE.length = s.quotientLE.length + 1 := by
  have hwidth : s.divisor.length ≤ (temp s).length := by
    rw [temp_length, hlen]
    omega
  have hroundlen : (round (temp s, s.divisor)).1.length = s.divisor.length + 1 := by
    calc
      (round (temp s, s.divisor)).1.length = (temp s).length :=
        round_fst_length _ hwidth
      _ = s.divisor.length + 1 := by rw [temp_length, hlen]
  have hret := dropHigh_length (round (temp s, s.divisor)).1 s.divisor.length hroundlen
  constructor
  · change (dropHigh (round (temp s, s.divisor)).1).length = _
    exact hret
  constructor
  · change s.inputMSB.tail.length + 1 = s.inputMSB.length
    cases hi : s.inputMSB with
    | nil => exact (hin hi).elim
    | cons b w => simp
  · change ((round (temp s, s.divisor)).2 ++ s.quotientLE).length = _
    rw [quotient_attach]
    simp

theorem evolved_remainder_value (s : State) (hpos : 0 < value s.divisor)
    (hrem : value s.remainder < value s.divisor)
    (hlen : s.remainder.length = s.divisor.length) :
    value (evolved s).remainder = value (temp s) % value s.divisor := by
  have htlt : value (temp s) < 2 * value s.divisor := by
    rw [temp_value]
    split <;> omega
  have hroundlt := round_lt (temp s, s.divisor) hpos htlt
  have hwidth : s.divisor.length ≤ (temp s).length := by
    rw [temp_length, hlen]
    omega
  have hroundlen : (round (temp s, s.divisor)).1.length = s.divisor.length + 1 := by
    calc
      (round (temp s, s.divisor)).1.length = (temp s).length :=
        round_fst_length _ hwidth
      _ = s.divisor.length + 1 := by rw [temp_length, hlen]
  change value (dropHigh (round (temp s, s.divisor)).1) = _
  rw [dropHigh_value _ s.divisor.length hroundlen]
  · exact round_value _ hpos htlt
  · have hp := BinarySubtract.value_lt_pow_length s.divisor
    exact lt_trans hroundlt hp

/-- The numeric quotient/remainder view carried by an encoded state. -/
def qrOf (s : State) : QR := ⟨value s.quotientLE, value s.remainder⟩

theorem qr_ext (a b : QR) (hq : a.q = b.q) (hr : a.r = b.r) : a = b := by
  cases a with
  | mk aq ar =>
    cases b with
    | mk bq br => simp_all

/-- One living list transition is exactly one semantic long-division step. -/
theorem evolved_qr (s : State) (hpos : 0 < value s.divisor)
    (hrem : value s.remainder < value s.divisor)
    (hlen : s.remainder.length = s.divisor.length) :
    qrOf (evolved s) =
      BinaryDivision.step (value s.divisor) (qrOf s) (s.inputMSB.headD false) := by
  have htlt : value (temp s) < 2 * value s.divisor := by
    rw [temp_value]
    split <;> omega
  apply qr_ext
  · change value ((round (temp s, s.divisor)).2 ++ s.quotientLE) = _
    rw [quotient_attach]
    by_cases htake : value s.divisor ≤ value (temp s)
    · have hb : takeSub (temp s, s.divisor) = true := by
        exact decide_eq_true htake
      have hbranch : value s.divisor ≤
          2 * value s.remainder + if s.inputMSB.headD false then 1 else 0 := by
        simpa only [temp_value] using htake
      rw [hb]
      rw [show value (true :: s.quotientLE) = 2 * value s.quotientLE + 1 by
        simp [value, Nat.bit]]
      simp only [BinaryDivision.step, qrOf, hbranch, ite_true]
    · have hb : takeSub (temp s, s.divisor) = false := by
        exact decide_eq_false htake
      have hbranch : ¬value s.divisor ≤
          2 * value s.remainder + if s.inputMSB.headD false then 1 else 0 := by
        simpa only [temp_value] using htake
      rw [hb]
      rw [show value (false :: s.quotientLE) = 2 * value s.quotientLE by
        simp [value, Nat.bit]]
      simp only [BinaryDivision.step, qrOf, hbranch, ite_false]
  · change value (evolved s).remainder = _
    rw [evolved_remainder_value s hpos hrem hlen]
    rw [temp_value]
    by_cases htake : value s.divisor ≤
        2 * value s.remainder + if s.inputMSB.headD false then 1 else 0
    · have hsub :
          2 * value s.remainder + (if s.inputMSB.headD false then 1 else 0) -
              value s.divisor < value s.divisor := by
        rw [temp_value] at htlt
        omega
      simp only [BinaryDivision.step, qrOf, htake, ite_true]
      rw [Nat.mod_eq_sub_mod htake, Nat.mod_eq_of_lt hsub]
    · have hlt :
          2 * value s.remainder + (if s.inputMSB.headD false then 1 else 0) <
            value s.divisor := by omega
      simp only [BinaryDivision.step, qrOf, htake, ite_false]
      exact Nat.mod_eq_of_lt hlt

theorem encode_length (s : State) :
    (encode s).length =
      2 * s.divisor.length + 2 * s.remainder.length + 2 * s.inputMSB.length +
        s.quotientLE.length + 3 := by
  simp [encode, pairB_length]
  omega

/-! ## Literal machine body -/

/-- OR-accumulating transition for the positive-divisor gate. -/
def positiveD (q b : Bool) : Bool × Option Bool := (q || b, none)

def positiveFin (q : Bool) : Option Bool := some q

theorem positiveD_run (q : Bool) (w : List Bool) :
    fstRun positiveD positiveFin q w = Computability.encodeBool (q || positiveBits w) := by
  induction w generalizing q with
  | nil => cases q <;> rfl
  | cons b w ih =>
    cases q <;> cases b <;> simp [fstRun, positiveD, positiveBits, ih]

theorem cpt_positiveBits :
    ComputableInPolyTime (fun w : List Bool => w) Computability.encodeBool positiveBits := by
  refine fst_polyTime _ _ _ positiveD positiveFin false ?_
  intro w
  rw [positiveD_run]
  rfl

/-- The next high-to-low dividend bit as a one-symbol string. -/
def nextBitD (q : Option Bool) (b : Bool) : Option Bool × Option Bool :=
  match q with
  | none => (some b, none)
  | some a => (some a, none)

def nextBitFin : Option Bool → Option Bool
  | none => some false
  | some b => some b

theorem nextBitD_some (b : Bool) (w : List Bool) :
    fstRun nextBitD nextBitFin (some b) w = [b] := by
  induction w with
  | nil => rfl
  | cons a w ih => simp [fstRun, nextBitD, ih]

theorem nextBitD_run (w : List Bool) :
    fstRun nextBitD nextBitFin none w = [w.headD false] := by
  cases w with
  | nil => rfl
  | cons b w => simp [fstRun, nextBitD, nextBitD_some]

theorem cpt_nextBit : CPTs (fun w => [w.headD false]) := by
  exact fst_polyTime _ _ _ nextBitD nextBitFin none (fun w => (nextBitD_run w).symm)

/-- The complete live-state predicate as an actual polynomial-time flag machine. -/
theorem cpt_liveFlag : CPTs (fun w => bflag (live w)) := by
  have hdiv : CPTs (fun w => (unpairB w).1) := cpt_unpairB1
  have hrest : CPTs (fun w => (unpairB w).2) := cpt_unpairB2
  have hrem : CPTs (fun w => (unpairB (unpairB w).2).1) := cpt_unpairB1_1 hrest
  have hrest2 : CPTs (fun w => (unpairB (unpairB w).2).2) := cpt_unpairB2_1 hrest
  have hin : CPTs (fun w => (unpairB (unpairB (unpairB w).2).2).1) :=
    cpt_unpairB1_1 hrest2
  have hq : CPTs (fun w => (unpairB (unpairB (unpairB w).2).2).2) :=
    cpt_unpairB2_1 hrest2
  have henc : CPTs (fun w => encode (decode w)) := by
    exact PEqualNP.Library.SearchHelpers.TwoSat.cptG
      (cpt_pairB2 hdiv (cpt_pairB2 hrem (cpt_pairB2 hin hq))) (fun _ => rfl)
  have hcanonical : CPTs (fun w => bflag (decide (encode (decode w) = w))) :=
    PEqualNP.Library.SearchHelpers.TwoSat.cpt_eqF henc cpt_id
  have hpositive : CPTs (fun w => bflag (positiveBits (decode w).divisor)) := by
    exact PEqualNP.Library.SearchHelpers.TwoSat.cptG
      (cpt_bitFlag (cpt_comp hdiv cpt_positiveBits)) (fun _ => rfl)
  have hinput : CPTs (fun w => bflag (!(decode w).inputMSB.isEmpty)) := by
    exact PEqualNP.Library.SearchHelpers.TwoSat.cptG
      (cpt_bitFlag
        (cpt_comp hin PEqualNP.Library.SearchHelpers.TwoSat.cpt_neS)) (fun _ => rfl)
  have hwidth0 : CPTs (fun w =>
      bflag (decide (blank (decode w).remainder = blank (decode w).divisor))) :=
    PEqualNP.Library.SearchHelpers.TwoSat.cpt_eqF
      (cpt_comp hrem cpt_blank) (cpt_comp hdiv cpt_blank)
  have hwidth : CPTs (fun w =>
      bflag (decide ((decode w).remainder.length = (decode w).divisor.length))) := by
    exact PEqualNP.Library.SearchHelpers.TwoSat.cptG hwidth0 (fun w => by
      simp [blank])
  have h12 : CPTs (fun w => bflag
      (decide (encode (decode w) = w) && positiveBits (decode w).divisor)) :=
    PEqualNP.Library.SearchHelpers.TwoSat.cptG
      (cpt_sel hcanonical (cpt_const []) hpositive)
      (fun w => PEqualNP.Library.SearchHelpers.TwoSat.flag_and _ _)
  have h123 : CPTs (fun w => bflag
      ((decide (encode (decode w) = w) && positiveBits (decode w).divisor) &&
        !(decode w).inputMSB.isEmpty)) :=
    PEqualNP.Library.SearchHelpers.TwoSat.cptG
      (cpt_sel h12 (cpt_const []) hinput)
      (fun w => PEqualNP.Library.SearchHelpers.TwoSat.flag_and _ _)
  have hall : CPTs (fun w => bflag
      (((decide (encode (decode w) = w) && positiveBits (decode w).divisor) &&
        !(decode w).inputMSB.isEmpty) &&
        decide ((decode w).remainder.length = (decode w).divisor.length))) :=
    PEqualNP.Library.SearchHelpers.TwoSat.cptG
      (cpt_sel h123 (cpt_const []) hwidth)
      (fun w => PEqualNP.Library.SearchHelpers.TwoSat.flag_and _ _)
  exact PEqualNP.Library.SearchHelpers.TwoSat.cptG hall (fun _ => rfl)

/-- The live branch assembled only from certified polynomial-time organs. -/
theorem cpt_evolvedEncode : CPTs (fun w => encode (evolved (decode w))) := by
  have hdiv : CPTs (fun w => (decode w).divisor) := cpt_unpairB1
  have hrest : CPTs (fun w => (unpairB w).2) := cpt_unpairB2
  have hrem : CPTs (fun w => (decode w).remainder) := cpt_unpairB1_1 hrest
  have hrest2 : CPTs (fun w => (unpairB (unpairB w).2).2) := cpt_unpairB2_1 hrest
  have hin : CPTs (fun w => (decode w).inputMSB) := cpt_unpairB1_1 hrest2
  have hq : CPTs (fun w => (decode w).quotientLE) := cpt_unpairB2_1 hrest2
  have htemp : CPTs (fun w => temp (decode w)) := by
    exact PEqualNP.Library.SearchHelpers.TwoSat.cptG
      (cpt_app2 (cpt_comp hin cpt_nextBit) hrem) (fun _ => rfl)
  have hround : ComputableInPolyTime (fun w : List Bool => w) encodePair
      (fun w => round (temp (decode w), (decode w).divisor)) :=
    cpt_comp (cpt_pair htemp hdiv) cpt_round
  have hroundRem : CPTs (fun w => (round (temp (decode w), (decode w).divisor)).1) :=
    cpt_comp hround cpt_fst
  have hroundBit : CPTs (fun w => (round (temp (decode w), (decode w).divisor)).2) :=
    cpt_comp hround cpt_snd
  have hreturned : CPTs (fun w =>
      dropHigh (round (temp (decode w), (decode w).divisor)).1) :=
    cpt_comp hroundRem cpt_dropHigh
  have htail : CPTs (fun w => (decode w).inputMSB.tail) := cpt_tail1 hin
  have hquot : CPTs (fun w =>
      (round (temp (decode w), (decode w).divisor)).2 ++ (decode w).quotientLE) :=
    cpt_app2 hroundBit hq
  exact PEqualNP.Library.SearchHelpers.TwoSat.cptG
    (cpt_pairB2 hdiv (cpt_pairB2 hreturned (cpt_pairB2 htail hquot))) (fun _ => rfl)

/-- One total regenerative step, preserving malformed or resting states byte-for-byte. -/
theorem cpt_step : CPTs step := by
  refine PEqualNP.Library.SearchHelpers.TwoSat.cptG
    (cpt_sel cpt_liveFlag cpt_id cpt_evolvedEncode) ?_
  intro w
  cases h : live w <;> simp [step, h, sel, bflag]

/-- A live transition shortens the encoded state by one bit; a resting transition is exact. -/
theorem step_length_le (w : List Bool) : (step w).length ≤ w.length := by
  by_cases h : live w = true
  · have hlive := live_decode w h
    have hshape := evolved_shapes (decode w) hlive.2.2.1 hlive.2.2.2
    simp only [step, h, ite_true]
    have hd : (evolved (decode w)).divisor.length = (decode w).divisor.length := rfl
    calc
      (encode (evolved (decode w))).length ≤ (encode (decode w)).length := by
        rw [encode_length, encode_length, hd, hshape.1, hshape.2.2]
        omega
      _ = w.length := congrArg List.length hlive.1
  · have hf : live w = false := by cases hw : live w <;> simp_all
    simp [step, hf]

/-- Iterate exactly once for each remaining dividend bit. -/
theorem cpt_run : CPTs (fun w => step^[(decode w).inputMSB.length] w) := by
  have hrest : CPTs (fun w => (unpairB w).2) := cpt_unpairB2
  have hrest2 : CPTs (fun w => (unpairB (unpairB w).2).2) := cpt_unpairB2_1 hrest
  have hin : CPTs (fun w => (decode w).inputMSB) := cpt_unpairB1_1 hrest2
  exact cpt_iterLen cpt_step step_length_le hin cpt_id

/-! ## Iterated semantic return -/

def runState (s : State) : State := decode (step^[s.inputMSB.length] (encode s))

theorem live_encode (s : State) (hpos : 0 < value s.divisor)
    (hin : s.inputMSB ≠ []) (hlen : s.remainder.length = s.divisor.length) :
    live (encode s) = true := by
  have hp : positiveBits s.divisor = true := (positiveBits_iff s.divisor).2 hpos
  simp [live, decode_encode, hp, hin, hlen]

theorem runState_cons (s : State) (hin : s.inputMSB ≠ [])
    (hlive : live (encode s) = true) : runState s = runState (evolved s) := by
  cases hi : s.inputMSB with
  | nil => exact (hin hi).elim
  | cons b input =>
    have hs : step (encode s) = encode (evolved s) := by simp [step, hlive]
    simp only [runState, hi, List.length_cons, Function.iterate_succ_apply]
    rw [hs]
    simp [evolved, hi]

theorem runState_spec (divisor remainder inputMSB quotientLE : List Bool)
    (hpos : 0 < value divisor) (hrem : value remainder < value divisor)
    (hlen : remainder.length = divisor.length) :
    let s : State := ⟨divisor, remainder, inputMSB, quotientLE⟩
    (runState s).divisor = divisor ∧
      (runState s).inputMSB = [] ∧
      qrOf (runState s) =
        inputMSB.foldl (BinaryDivision.step (value divisor)) (qrOf s) := by
  induction inputMSB generalizing remainder quotientLE with
  | nil => simp [runState, qrOf]
  | cons b input ih =>
    let s : State := ⟨divisor, remainder, b :: input, quotientLE⟩
    change (runState s).divisor = divisor ∧
      (runState s).inputMSB = [] ∧
      qrOf (runState s) =
        (b :: input).foldl (BinaryDivision.step (value divisor)) (qrOf s)
    have hin : s.inputMSB ≠ [] := by simp [s]
    have hlive : live (encode s) = true := live_encode s hpos hin hlen
    have hrun : runState s = runState (evolved s) := runState_cons s hin hlive
    have hshape := evolved_shapes s hin hlen
    have hrem' : value (evolved s).remainder < value divisor := by
      change value (evolved s).remainder < value s.divisor
      rw [evolved_remainder_value s hpos hrem hlen]
      exact Nat.mod_lt _ hpos
    have hlen' : (evolved s).remainder.length = divisor.length := by
      simpa [s] using hshape.1
    have ih' := ih (remainder := (evolved s).remainder)
      (quotientLE := (evolved s).quotientLE) hrem' hlen'
    have hs' :
        (⟨divisor, (evolved s).remainder, input, (evolved s).quotientLE⟩ : State) =
          evolved s := by
      simp [s, evolved]
    rw [hs'] at ih'
    have hqr : qrOf (evolved s) =
        BinaryDivision.step (value divisor) (qrOf s) b := by
      simpa [s] using evolved_qr s hpos hrem hlen
    rw [hrun]
    simpa only [List.foldl_cons, hqr] using ih'

theorem runState_shapes (divisor remainder inputMSB quotientLE : List Bool)
    (hpos : 0 < value divisor) (hrem : value remainder < value divisor)
    (hlen : remainder.length = divisor.length) :
    let s : State := ⟨divisor, remainder, inputMSB, quotientLE⟩
    let out := runState s
    out.divisor = divisor ∧ out.remainder.length = divisor.length ∧
      out.inputMSB = [] ∧
      out.quotientLE.length = quotientLE.length + inputMSB.length := by
  induction inputMSB generalizing remainder quotientLE with
  | nil => simp [runState, hlen]
  | cons b input ih =>
    let s : State := ⟨divisor, remainder, b :: input, quotientLE⟩
    change (runState s).divisor = divisor ∧
      (runState s).remainder.length = divisor.length ∧
      (runState s).inputMSB = [] ∧
      (runState s).quotientLE.length = quotientLE.length + (b :: input).length
    have hin : s.inputMSB ≠ [] := by simp [s]
    have hlive : live (encode s) = true := live_encode s hpos hin hlen
    have hrun : runState s = runState (evolved s) := runState_cons s hin hlive
    have hshape := evolved_shapes s hin hlen
    have hrem' : value (evolved s).remainder < value divisor := by
      change value (evolved s).remainder < value s.divisor
      rw [evolved_remainder_value s hpos hrem hlen]
      exact Nat.mod_lt _ hpos
    have hlen' : (evolved s).remainder.length = divisor.length := by
      simpa [s] using hshape.1
    have ih' := ih (remainder := (evolved s).remainder)
      (quotientLE := (evolved s).quotientLE) hrem' hlen'
    have hs' :
        (⟨divisor, (evolved s).remainder, input, (evolved s).quotientLE⟩ : State) =
          evolved s := by
      simp [s, evolved]
    rw [hs'] at ih'
    rw [hrun]
    refine ⟨ih'.1, ih'.2.1, ih'.2.2.1, ?_⟩
    calc
      (runState (evolved s)).quotientLE.length =
          (evolved s).quotientLE.length + input.length := ih'.2.2.2
      _ = (quotientLE.length + 1) + input.length := by rw [hshape.2.2]
      _ = quotientLE.length + (b :: input).length := by simp; omega

def initial (p : List Bool × List Bool) : State :=
  ⟨p.2, blank p.2, p.1.reverse, []⟩

def divisionResult (p : List Bool × List Bool) : List Bool × List Bool :=
  let out := runState (initial p)
  (out.quotientLE, out.remainder)

theorem value_blank (w : List Bool) : value (blank w) = 0 := by
  unfold blank
  induction w with
  | nil => rfl
  | cons b w ih =>
    simp only [List.map_cons, value, List.foldr_cons]
    change List.foldr Nat.bit 0 (List.map (fun _ => false) w) = 0 at ih
    rw [ih]
    rfl

theorem runState_initial_spec (p : List Bool × List Bool)
    (hpos : 0 < value p.2) :
    let out := runState (initial p)
    out.divisor = p.2 ∧ out.inputMSB = [] ∧
      qrOf out = divModMSB (value p.2) p.1.reverse := by
  have hrem : value (blank p.2) < value p.2 := by rw [value_blank]; exact hpos
  have hlen : (blank p.2).length = p.2.length := by simp [blank]
  have h := runState_spec p.2 (blank p.2) p.1.reverse [] hpos hrem hlen
  change (runState (initial p)).divisor = p.2 ∧
    (runState (initial p)).inputMSB = [] ∧
    qrOf (runState (initial p)) =
      p.1.reverse.foldl (BinaryDivision.step (value p.2)) (qrOf (initial p)) at h
  have hzero : qrOf (initial p) = ⟨0, 0⟩ := by
    apply qr_ext
    · rfl
    · exact value_blank p.2
  rw [hzero] at h
  simpa only [divModMSB] using h

theorem divisionResult_spec (p : List Bool × List Bool)
    (hpos : 0 < value p.2) :
    value (divisionResult p).1 = value p.1 / value p.2 ∧
      value (divisionResult p).2 = value p.1 % value p.2 := by
  have hrun := (runState_initial_spec p hpos).2.2
  have hs := divModMSB_spec (value p.2) hpos p.1.reverse
  rw [valueMSB_reverse] at hs
  have huniq : value p.1 / value p.2 = (divModMSB (value p.2) p.1.reverse).q ∧
      value p.1 % value p.2 = (divModMSB (value p.2) p.1.reverse).r :=
    (Nat.div_mod_unique hpos).2 ⟨hs.1, hs.2⟩
  have hq := congrArg QR.q hrun
  have hr := congrArg QR.r hrun
  exact ⟨hq.trans huniq.1.symm, hr.trans huniq.2.symm⟩

theorem divisionResult_lengths (p : List Bool × List Bool)
    (hpos : 0 < value p.2) :
    (divisionResult p).1.length = p.1.length ∧
      (divisionResult p).2.length = p.2.length := by
  have hrem : value (blank p.2) < value p.2 := by rw [value_blank]; exact hpos
  have hlen : (blank p.2).length = p.2.length := by simp [blank]
  have hs := runState_shapes p.2 (blank p.2) p.1.reverse [] hpos hrem hlen
  constructor
  · change (runState (initial p)).quotientLE.length = p.1.length
    simpa [initial] using hs.2.2.2
  · change (runState (initial p)).remainder.length = p.2.length
    simpa [initial] using hs.2.1

/-- A self-delimiting pair constructor over an arbitrary encoded source. -/
theorem cpt_pairB_source {alpha gamma : Type} [Fintype gamma] [Inhabited gamma]
    {ea : alpha → List gamma} {f g : alpha → List Bool}
    (hf : ComputableInPolyTime ea (fun w : List Bool => w) f)
    (hg : ComputableInPolyTime ea (fun w : List Bool => w) g) :
    ComputableInPolyTime ea (fun w : List Bool => w) (fun a => pairB (f a) (g a)) :=
  cpt_comp (cpt_pairG hf hg) cpt_pairB

theorem cpt_initialCode :
    ComputableInPolyTime encodePair (fun w : List Bool => w) (fun p => encode (initial p)) := by
  have hx : ComputableInPolyTime encodePair (fun w : List Bool => w)
      (fun p : List Bool × List Bool => p.1) := cpt_fst
  have hk : ComputableInPolyTime encodePair (fun w : List Bool => w)
      (fun p : List Bool × List Bool => p.2) := cpt_snd
  have hrev := cpt_comp hx PEqualNP.Library.L099
  have hblank := cpt_comp hk cpt_blank
  have hnil := cpt_comp hx (cpt_const [])
  have h3 := cpt_pairB_source hrev hnil
  have h2 := cpt_pairB_source hblank h3
  exact cpt_congr (cpt_pairB_source hk h2) (fun _ => rfl)

theorem cpt_finish : ComputableInPolyTime (fun w : List Bool => w) encodePair (fun w =>
    ((decode w).quotientLE, (decode w).remainder)) := by
  have hrest : CPTs (fun w => (unpairB w).2) := cpt_unpairB2
  have hrem : CPTs (fun w => (decode w).remainder) := cpt_unpairB1_1 hrest
  have hrest2 : CPTs (fun w => (unpairB (unpairB w).2).2) := cpt_unpairB2_1 hrest
  have hq : CPTs (fun w => (decode w).quotientLE) := cpt_unpairB2_1 hrest2
  exact cpt_pair hq hrem

/-- The complete pair-to-pair binary division path is an actual polynomial-time TM2. -/
theorem cpt_divisionResult :
    ComputableInPolyTime encodePair encodePair divisionResult := by
  have hrun : ComputableInPolyTime encodePair (fun w : List Bool => w)
      (fun p => step^[(initial p).inputMSB.length] (encode (initial p))) := by
    refine cpt_congr (cpt_comp cpt_initialCode cpt_run) ?_
    intro p
    simp only [decode_encode]
  refine cpt_congr (cpt_comp hrun cpt_finish) ?_
  intro p
  rfl

/- Downstream arithmetic uses the certified interface, not the iterator's anatomy. -/
attribute [irreducible] divisionResult

end PEqualNP.InterfaceAudit.RegenerativeState

#print axioms PEqualNP.InterfaceAudit.RegenerativeState.positiveBits_iff
#print axioms PEqualNP.InterfaceAudit.RegenerativeState.temp_value
#print axioms PEqualNP.InterfaceAudit.RegenerativeState.evolved_shapes
#print axioms PEqualNP.InterfaceAudit.RegenerativeState.evolved_remainder_value
#print axioms PEqualNP.InterfaceAudit.RegenerativeState.evolved_qr
#print axioms PEqualNP.InterfaceAudit.RegenerativeState.encode_length
#print axioms PEqualNP.InterfaceAudit.RegenerativeState.cpt_liveFlag
#print axioms PEqualNP.InterfaceAudit.RegenerativeState.cpt_evolvedEncode
#print axioms PEqualNP.InterfaceAudit.RegenerativeState.cpt_step
#print axioms PEqualNP.InterfaceAudit.RegenerativeState.step_length_le
#print axioms PEqualNP.InterfaceAudit.RegenerativeState.cpt_run
#print axioms PEqualNP.InterfaceAudit.RegenerativeState.live_encode
#print axioms PEqualNP.InterfaceAudit.RegenerativeState.runState_cons
#print axioms PEqualNP.InterfaceAudit.RegenerativeState.runState_spec
#print axioms PEqualNP.InterfaceAudit.RegenerativeState.runState_shapes
#print axioms PEqualNP.InterfaceAudit.RegenerativeState.runState_initial_spec
#print axioms PEqualNP.InterfaceAudit.RegenerativeState.divisionResult_spec
#print axioms PEqualNP.InterfaceAudit.RegenerativeState.divisionResult_lengths
#print axioms PEqualNP.InterfaceAudit.RegenerativeState.cpt_divisionResult

