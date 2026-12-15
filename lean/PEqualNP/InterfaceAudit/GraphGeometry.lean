import PEqualNP.InterfaceAudit.TernaryDigit
import Mathlib.Data.Nat.Sqrt

/-!
# Unary square-root clock for graph geometry

The flattened graph body has side length `Nat.sqrt x.length`. Consecutive odd
shells expose that side length using only subtraction and counters:

`1 + 3 + ... + (2 * r - 1) = r ^ 2`.

The semantic state below is the closed form later implemented by the TM2.
-/

namespace PEqualNP.InterfaceAudit.GraphGeometry

open PEqualNP.Library PEqualNP.Library.Machines
open PEqualNP.Library.Universal

local notation "CPTs" =>
  ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)

structure ShellState where
  remaining : ℕ
  odd : ℕ
  rows : ℕ
  deriving DecidableEq, Repr

def shellInit (N : ℕ) : ShellState := ⟨N, 1, 0⟩

def shellAt (N r : ℕ) : ShellState :=
  ⟨N - r * r, 2 * r + 1, r⟩

def shellStep (s : ShellState) : ShellState :=
  if s.odd ≤ s.remaining then
    ⟨s.remaining - s.odd, s.odd + 2, s.rows + 1⟩
  else s

theorem shellInit_eq (N : ℕ) : shellInit N = shellAt N 0 := by
  simp [shellInit, shellAt]

theorem shellAt_step (N r : ℕ) (hfit : (r + 1) * (r + 1) ≤ N) :
    shellStep (shellAt N r) = shellAt N (r + 1) := by
  have hsq : r * r ≤ N := by nlinarith
  have hpay : 2 * r + 1 ≤ N - r * r := by
    rw [Nat.le_sub_iff_add_le hsq]
    nlinarith
  have hsub : N - r * r - (2 * r + 1) = N - (r + 1) * (r + 1) := by
    rw [Nat.sub_sub]
    congr 1
    ring
  simp [shellStep, shellAt, hpay, hsub]
  ring

theorem shell_iter_at (N r : ℕ) (hroot : r ≤ Nat.sqrt N) :
    shellStep^[r] (shellInit N) = shellAt N r := by
  induction r with
  | zero => exact shellInit_eq N
  | succ r ih =>
    have hr : r ≤ Nat.sqrt N := by omega
    have hfit : (r + 1) * (r + 1) ≤ N := (Nat.le_sqrt.mp hroot)
    rw [Function.iterate_succ_apply', ih hr, shellAt_step N r hfit]

theorem shellAt_sqrt_fixed (N : ℕ) :
    shellStep (shellAt N (Nat.sqrt N)) = shellAt N (Nat.sqrt N) := by
  let r := Nat.sqrt N
  have hsq : r * r ≤ N := Nat.sqrt_le N
  have hlt : N < (r + 1) * (r + 1) := Nat.lt_succ_sqrt N
  have hstop : ¬(2 * r + 1 ≤ N - r * r) := by
    rw [Nat.le_sub_iff_add_le hsq]
    nlinarith
  simp [shellStep, shellAt, r, hstop]

theorem shell_run (N : ℕ) :
    shellStep^[N + 1] (shellInit N) = shellAt N (Nat.sqrt N) := by
  have hrle : Nat.sqrt N ≤ N + 1 := (Nat.sqrt_le_self N).trans (Nat.le_succ N)
  have hsplit : N + 1 - Nat.sqrt N + Nat.sqrt N = N + 1 := Nat.sub_add_cancel hrle
  rw [← hsplit, Function.iterate_add_apply, shell_iter_at N (Nat.sqrt N) le_rfl]
  exact Function.iterate_fixed (shellAt_sqrt_fixed N) _

def sqrtClock (N : ℕ) : ℕ :=
  (shellStep^[N + 1] (shellInit N)).rows

theorem sqrtClock_eq (N : ℕ) : sqrtClock N = Nat.sqrt N := by
  rw [sqrtClock, shell_run]
  rfl

/-! ## Literal unary machine body -/

def onesD (_ : Unit) (_ : Bool) : Unit × Option Bool := ((), some true)

def ones (w : List Bool) : List Bool :=
  fstRun onesD (fun _ => none) () w

theorem ones_run (w : List Bool) : ones w = List.replicate w.length true := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    change true :: ones w = List.replicate (w.length + 1) true
    rw [ih]
    rfl

theorem ones_length (w : List Bool) : (ones w).length = w.length := by
  rw [ones_run, List.length_replicate]

theorem cpt_ones : CPTs ones :=
  fst_polyTime _ _ _ onesD (fun _ => none) () (fun _ => rfl)

structure ShellBits where
  remaining : List Bool
  odd : List Bool
  rows : List Bool
  deriving DecidableEq, Repr

def encodeShell (s : ShellBits) : List Bool :=
  pairB s.remaining (pairB s.odd s.rows)

def decodeShell (w : List Bool) : ShellBits :=
  ⟨(unpairB w).1, (unpairB (unpairB w).2).1, (unpairB (unpairB w).2).2⟩

@[simp] theorem decode_encodeShell (s : ShellBits) : decodeShell (encodeShell s) = s := by
  simp [decodeShell, encodeShell, unpairB_pairB]

def shellBitsStep (s : ShellBits) : ShellBits :=
  if s.odd.length ≤ s.remaining.length then
    ⟨s.remaining.drop s.odd.length, true :: true :: s.odd, true :: s.rows⟩
  else s

def shellLengths (s : ShellBits) : ShellState :=
  ⟨s.remaining.length, s.odd.length, s.rows.length⟩

theorem shellBitsStep_lengths (s : ShellBits) :
    shellLengths (shellBitsStep s) = shellStep (shellLengths s) := by
  by_cases h : s.odd.length ≤ s.remaining.length
  · simp [shellBitsStep, shellLengths, shellStep, h, List.length_drop]
  · simp [shellBitsStep, shellLengths, shellStep, h]

theorem shellBits_iter_lengths (s : ShellBits) (m : ℕ) :
    shellLengths (shellBitsStep^[m] s) = shellStep^[m] (shellLengths s) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      shellBitsStep_lengths, ih]

def shellCodeStep (w : List Bool) : List Bool :=
  if encodeShell (decodeShell w) = w then encodeShell (shellBitsStep (decodeShell w)) else w

theorem shellCodeStep_encode (s : ShellBits) :
    shellCodeStep (encodeShell s) = encodeShell (shellBitsStep s) := by
  simp [shellCodeStep]

theorem shellCode_iter_encode (s : ShellBits) (m : ℕ) :
    shellCodeStep^[m] (encodeShell s) = encodeShell (shellBitsStep^[m] s) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
      shellCodeStep_encode]

theorem encodeShell_length (s : ShellBits) :
    (encodeShell s).length = 2 * s.remaining.length + 2 * s.odd.length + s.rows.length + 2 := by
  simp [encodeShell, pairB_length]
  omega

theorem shellCodeStep_length (w : List Bool) :
    (shellCodeStep w).length ≤ w.length + 5 := by
  by_cases hcanonical : encodeShell (decodeShell w) = w
  · simp only [shellCodeStep, hcanonical, ite_true]
    calc
      (encodeShell (shellBitsStep (decodeShell w))).length ≤
          (encodeShell (decodeShell w)).length + 5 := by
        rw [encodeShell_length, encodeShell_length]
        by_cases hfit : (decodeShell w).odd.length ≤ (decodeShell w).remaining.length
        · rw [show shellBitsStep (decodeShell w) =
              ⟨(decodeShell w).remaining.drop (decodeShell w).odd.length,
                true :: true :: (decodeShell w).odd, true :: (decodeShell w).rows⟩ by
              simp [shellBitsStep, hfit]]
          simp only [List.length_drop, List.length_cons]
          omega
        · rw [show shellBitsStep (decodeShell w) = decodeShell w by
              simp [shellBitsStep, hfit]]
          omega
      _ = w.length + 5 := by rw [hcanonical]
  · simp [shellCodeStep, hcanonical]

theorem tail_iter (k : ℕ) (w : List Bool) : List.tail^[k] w = w.drop k := by
  induction k generalizing w with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    cases w with
    | nil => exact Function.iterate_fixed rfl k
    | cons b w => simpa using ih w

theorem cpt_shellCodeStep : CPTs shellCodeStep := by
  have hrem : CPTs (fun w => (decodeShell w).remaining) := cpt_unpairB1
  have hrest : CPTs (fun w => (unpairB w).2) := cpt_unpairB2
  have hodd : CPTs (fun w => (decodeShell w).odd) := cpt_unpairB1_1 hrest
  have hrows : CPTs (fun w => (decodeShell w).rows) := cpt_unpairB2_1 hrest
  have henc : CPTs (fun w => encodeShell (decodeShell w)) :=
    cpt_pairB2 hrem (cpt_pairB2 hodd hrows)
  have hcanonical := PEqualNP.Library.SearchHelpers.TwoSat.cpt_eqF henc cpt_id
  have hfit0 := cpt_comp (cpt_pair hrem hodd) LenCmp.lenLE_polyTime
  have hfit : CPTs (fun w => bflag
      (decide ((decodeShell w).odd.length ≤ (decodeShell w).remaining.length))) :=
    PEqualNP.Library.SearchHelpers.TwoSat.cptG (cpt_bitFlag hfit0) (fun _ => rfl)
  have hdrop : CPTs (fun w =>
      (decodeShell w).remaining.drop (decodeShell w).odd.length) := by
    have hiter := cpt_iterLen cpt_tail (fun z => by simp) hodd hrem
    exact PEqualNP.Library.SearchHelpers.TwoSat.cptG hiter (fun w => by
      rw [tail_iter])
  have hevolved : CPTs (fun w => encodeShell
      ⟨(decodeShell w).remaining.drop (decodeShell w).odd.length,
        true :: true :: (decodeShell w).odd, true :: (decodeShell w).rows⟩) :=
    cpt_pairB2 hdrop
      (cpt_pairB2 (cpt_cons1 true (cpt_cons1 true hodd)) (cpt_cons1 true hrows))
  have hlive : CPTs (fun w => bflag
      (decide (encodeShell (decodeShell w) = w) &&
        decide ((decodeShell w).odd.length ≤ (decodeShell w).remaining.length))) :=
    PEqualNP.Library.SearchHelpers.TwoSat.cptG
      (cpt_sel hcanonical (cpt_const []) hfit)
      (fun w => PEqualNP.Library.SearchHelpers.TwoSat.flag_and _ _)
  exact PEqualNP.Library.SearchHelpers.TwoSat.cptG
    (cpt_sel hlive cpt_id hevolved) (fun w => by
      by_cases hc : encodeShell (decodeShell w) = w
      · by_cases hf : (decodeShell w).odd.length ≤ (decodeShell w).remaining.length
        · simp [shellCodeStep, shellBitsStep, hc, hf, sel, bflag]
        · simp [shellCodeStep, shellBitsStep, hc, hf, sel, bflag]
      · simp [shellCodeStep, hc, sel, bflag])

def shellBitsInit (x : List Bool) : ShellBits := ⟨ones x, [true], []⟩

def sqrtRunCode (x : List Bool) : List Bool :=
  shellCodeStep^[(true :: x).length] (encodeShell (shellBitsInit x))

def sqrtClockBits (x : List Bool) : List Bool :=
  (decodeShell (sqrtRunCode x)).rows

theorem shellBitsInit_lengths (x : List Bool) :
    shellLengths (shellBitsInit x) = shellInit x.length := by
  simp [shellLengths, shellBitsInit, shellInit, ones_length]

theorem sqrtClockBits_length (x : List Bool) :
    (sqrtClockBits x).length = Nat.sqrt x.length := by
  unfold sqrtClockBits sqrtRunCode
  rw [show (true :: x).length = x.length + 1 by simp, shellCode_iter_encode,
    decode_encodeShell]
  calc
    (shellBitsStep^[x.length + 1] (shellBitsInit x)).rows.length =
        (shellLengths (shellBitsStep^[x.length + 1] (shellBitsInit x))).rows := rfl
    _ = (shellStep^[x.length + 1] (shellInit x.length)).rows := by
      rw [shellBits_iter_lengths, shellBitsInit_lengths]
    _ = Nat.sqrt x.length := by rw [shell_run]; rfl

theorem cpt_sqrtClockBits : CPTs sqrtClockBits := by
  have hinit : CPTs (fun x => encodeShell (shellBitsInit x)) :=
    cpt_pairB2 cpt_ones (cpt_pairB2 (cpt_const [true]) (cpt_const []))
  have hrun : CPTs sqrtRunCode := by
    exact cpt_iterGrow cpt_shellCodeStep 5 shellCodeStep_length
      (cpt_cons1 true cpt_id) hinit
  have hrest : CPTs (fun w => (unpairB w).2) := cpt_unpairB2
  have hrows : CPTs (fun w => (decodeShell w).rows) := cpt_unpairB2_1 hrest
  exact PEqualNP.Library.SearchHelpers.TwoSat.cptG
    (cpt_comp hrun hrows) (fun _ => rfl)

end PEqualNP.InterfaceAudit.GraphGeometry

#print axioms PEqualNP.InterfaceAudit.GraphGeometry.shellAt_step
#print axioms PEqualNP.InterfaceAudit.GraphGeometry.shell_run
#print axioms PEqualNP.InterfaceAudit.GraphGeometry.sqrtClock_eq
#print axioms PEqualNP.InterfaceAudit.GraphGeometry.sqrtClockBits_length
#print axioms PEqualNP.InterfaceAudit.GraphGeometry.cpt_sqrtClockBits

