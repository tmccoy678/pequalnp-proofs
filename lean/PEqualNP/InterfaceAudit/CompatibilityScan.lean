import PEqualNP.InterfaceAudit.CompatibilityCell
import PEqualNP.Library.SearchHelpers.TableauStepWLoop

/-!
# Bounded compatibility scan

The semantic score is independent of its iterator: visit every `(t, s)` in the
finite `L × L` square and preserve one Boolean exactly when each shared
compatibility cell returns true. The encoded body below this score may change;
the quantified relation is the port it must return.
-/

namespace PEqualNP.InterfaceAudit.CompatibilityScan

open PEqualNP.Library PEqualNP.Library.Machines PEqualNP.Library.Universal
open PEqualNP.InterfaceAudit.BinaryDivision
open PEqualNP.InterfaceAudit.GraphAddress
open PEqualNP.InterfaceAudit.CompatibilityCell

local notation "CPTs" =>
  ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)

def scanPairs (L : ℕ) (good : ℕ → ℕ → Bool) : Bool :=
  (List.range L).all fun t => (List.range L).all fun s => good t s

theorem scanPairs_eq_true_iff (L : ℕ) (good : ℕ → ℕ → Bool) :
    scanPairs L good = true ↔ ∀ t s : ℕ, t < L → s < L → good t s = true := by
  simp only [scanPairs, List.all_eq_true, List.mem_range]
  constructor
  · intro h t s ht hs
    exact h t ht s hs
  · intro h t ht s hs
    exact h t s ht hs

def goodAt (x : List Bool) (n L : ℕ) (i a j b t s : ℕ) : Bool :=
  decide (x.getD (publicIndex n L i j t s) false = true →
    (a / 3 ^ t) % 3 ≠ (b / 3 ^ s) % 3)

def compatibilityScan (x : List Bool) (n L i a j b : ℕ) : Bool :=
  scanPairs L (goodAt x n L i a j b)

theorem compatibilityScan_eq_true_iff (x : List Bool) (n L i a j b : ℕ) :
    compatibilityScan x n L i a j b = true ↔
      ∀ t s : ℕ, t < L → s < L →
        x.getD (publicIndex n L i j t s) false = true →
          (a / 3 ^ t) % 3 ≠ (b / 3 ^ s) % 3 := by
  rw [compatibilityScan, scanPairs_eq_true_iff]
  constructor
  · intro h t s ht hs hedge
    have hg : x.getD (publicIndex n L i j t s) false = true →
        (a / 3 ^ t) % 3 ≠ (b / 3 ^ s) % 3 := by
      simpa only [goodAt, decide_eq_true_eq] using h t s ht hs
    exact hg hedge
  · intro h t s ht hs
    simp only [goodAt, decide_eq_true_eq]
    exact fun hedge => h t s ht hs hedge

structure Cursor where
  t : ℕ
  s : ℕ
  remaining : ℕ
  ok : Bool
  deriving DecidableEq, Repr

def rowPrefix (good : ℕ → ℕ → Bool) (t k : ℕ) : Bool :=
  (List.range k).all (good t)

def gridPrefix (L : ℕ) (good : ℕ → ℕ → Bool) (r : ℕ) : Bool :=
  (List.range r).all fun t => rowPrefix good t L

def cursorStep (L : ℕ) (good : ℕ → ℕ → Bool) (q : Cursor) : Cursor :=
  let ok' := q.ok && good q.t q.s
  if q.remaining = 1 then
    ⟨q.t + 1, 0, L, ok'⟩
  else
    ⟨q.t, q.s + 1, q.remaining - 1, ok'⟩

theorem list_all_append {α : Type} (p : α → Bool) (xs ys : List α) :
    (xs ++ ys).all p = (xs.all p && ys.all p) :=
  List.all_append

theorem rowPrefix_succ (good : ℕ → ℕ → Bool) (t k : ℕ) :
    rowPrefix good t (k + 1) = (rowPrefix good t k && good t k) := by
  rw [rowPrefix, rowPrefix, List.range_succ, list_all_append]
  simp

theorem gridPrefix_succ (L : ℕ) (good : ℕ → ℕ → Bool) (r : ℕ) :
    gridPrefix L good (r + 1) =
      (gridPrefix L good r && rowPrefix good r L) := by
  rw [gridPrefix, gridPrefix, List.range_succ, list_all_append]
  simp

theorem row_iter_before (L t k : ℕ) (ok : Bool) (good : ℕ → ℕ → Bool)
    (hk : k < L) :
    (cursorStep L good)^[k] ⟨t, 0, L, ok⟩ =
      ⟨t, k, L - k, ok && rowPrefix good t k⟩ := by
  induction k with
  | zero => simp [rowPrefix]
  | succ k ih =>
      rw [Function.iterate_succ_apply', ih (by omega)]
      have hsub : 2 ≤ L - k := Nat.le_sub_of_add_le (by omega)
      have hrem : L - k ≠ 1 := by omega
      simp [cursorStep, hrem, rowPrefix_succ, Bool.and_assoc, Nat.sub_sub]

theorem row_iter_full (L t : ℕ) (ok : Bool) (good : ℕ → ℕ → Bool)
    (hL : 0 < L) :
    (cursorStep L good)^[L] ⟨t, 0, L, ok⟩ =
      ⟨t + 1, 0, L, ok && rowPrefix good t L⟩ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hL)
  rw [Function.iterate_succ_apply', row_iter_before (k + 1) t k ok good (by omega)]
  rw [show k + 1 - k = 1 by omega]
  simp [cursorStep, rowPrefix_succ, Bool.and_assoc]

theorem rows_iter (L r : ℕ) (ok : Bool) (good : ℕ → ℕ → Bool)
    (hL : 0 < L) (hr : r ≤ L) :
    (cursorStep L good)^[r * L] ⟨0, 0, L, ok⟩ =
      ⟨r, 0, L, ok && gridPrefix L good r⟩ := by
  induction r with
  | zero => simp [gridPrefix]
  | succ r ih =>
      rw [Nat.succ_mul, Nat.add_comm (r * L) L, Function.iterate_add_apply,
        ih (by omega), row_iter_full L r (ok && gridPrefix L good r) good hL]
      rw [gridPrefix_succ]
      simp [Bool.and_assoc]

def scanCursor (L : ℕ) (good : ℕ → ℕ → Bool) : Cursor :=
  (cursorStep L good)^[L * L] ⟨0, 0, L, true⟩

theorem scanCursor_ok (L : ℕ) (good : ℕ → ℕ → Bool) :
    (scanCursor L good).ok = scanPairs L good := by
  cases L with
  | zero => simp [scanCursor, scanPairs]
  | succ L =>
      rw [scanCursor, rows_iter (L + 1) (L + 1) true good (by omega) le_rfl]
      simp [gridPrefix, rowPrefix, scanPairs]

def encodeBase (x n L i a j b : List Bool) : List Bool :=
  pairB x (pairB n (pairB L (pairB i (pairB a (pairB j b)))))

def baseRest1 (w : List Bool) : List Bool := (unpairB w).2
def baseRest2 (w : List Bool) : List Bool := (unpairB (baseRest1 w)).2
def baseRest3 (w : List Bool) : List Bool := (unpairB (baseRest2 w)).2
def baseRest4 (w : List Bool) : List Bool := (unpairB (baseRest3 w)).2
def baseRest5 (w : List Bool) : List Bool := (unpairB (baseRest4 w)).2

def baseX (w : List Bool) : List Bool := (unpairB w).1
def baseN (w : List Bool) : List Bool := (unpairB (baseRest1 w)).1
def baseL (w : List Bool) : List Bool := (unpairB (baseRest2 w)).1
def baseI (w : List Bool) : List Bool := (unpairB (baseRest3 w)).1
def baseA (w : List Bool) : List Bool := (unpairB (baseRest4 w)).1
def baseJ (w : List Bool) : List Bool := (unpairB (baseRest5 w)).1
def baseB (w : List Bool) : List Bool := (unpairB (baseRest5 w)).2

structure BitCursor where
  base : List Bool
  t : List Bool
  s : List Bool
  remaining : List Bool
  ok : List Bool
  deriving DecidableEq, Repr

def encodeBitCursor (q : BitCursor) : List Bool :=
  pairB q.base (pairB q.t (pairB q.s (pairB q.remaining q.ok)))

def decodeBitCursor (w : List Bool) : BitCursor :=
  ⟨(unpairB w).1,
   (unpairB (unpairB w).2).1,
   (unpairB (unpairB (unpairB w).2).2).1,
   (unpairB (unpairB (unpairB (unpairB w).2).2).2).1,
   (unpairB (unpairB (unpairB (unpairB w).2).2).2).2⟩

@[simp] theorem decode_encodeBitCursor (q : BitCursor) :
    decodeBitCursor (encodeBitCursor q) = q := by
  simp [decodeBitCursor, encodeBitCursor, unpairB_pairB]

def cellInput (q : BitCursor) : List Bool :=
  encodeCell (baseX q.base) (baseN q.base) (baseL q.base)
    (baseI q.base) (baseA q.base) (baseJ q.base) (baseB q.base) q.t q.s

def nextOk (q : BitCursor) : List Bool :=
  sel q.ok [] (compatibleFlag (cellInput q))

def bitCursorStep (q : BitCursor) : BitCursor :=
  let ok' := nextOk q
  if q.remaining.tail = [] then
    ⟨q.base, true :: q.t, [], GraphGeometry.ones (baseL q.base), ok'⟩
  else
    ⟨q.base, q.t, true :: q.s, q.remaining.tail, ok'⟩

def cursorCodeStep (w : List Bool) : List Bool :=
  encodeBitCursor (bitCursorStep (decodeBitCursor w))

def encodeCursorMeaning (base : List Bool) (q : Cursor) : List Bool :=
  encodeBitCursor ⟨base, un q.t, un q.s, un q.remaining, bflag q.ok⟩

def baseGood (x n L i a j b : List Bool) (t s : ℕ) : Bool :=
  goodAt x n.length L.length (value i) (value a) (value j) (value b) t s

@[simp] theorem baseX_encode (x n L i a j b : List Bool) :
    baseX (encodeBase x n L i a j b) = x := by
  simp [baseX, encodeBase, unpairB_pairB]

@[simp] theorem baseN_encode (x n L i a j b : List Bool) :
    baseN (encodeBase x n L i a j b) = n := by
  simp [baseN, baseRest1, encodeBase, unpairB_pairB]

@[simp] theorem baseL_encode (x n L i a j b : List Bool) :
    baseL (encodeBase x n L i a j b) = L := by
  simp [baseL, baseRest1, baseRest2, encodeBase, unpairB_pairB]

@[simp] theorem baseI_encode (x n L i a j b : List Bool) :
    baseI (encodeBase x n L i a j b) = i := by
  simp [baseI, baseRest1, baseRest2, baseRest3, encodeBase, unpairB_pairB]

@[simp] theorem baseA_encode (x n L i a j b : List Bool) :
    baseA (encodeBase x n L i a j b) = a := by
  simp [baseA, baseRest1, baseRest2, baseRest3, baseRest4, encodeBase, unpairB_pairB]

@[simp] theorem baseJ_encode (x n L i a j b : List Bool) :
    baseJ (encodeBase x n L i a j b) = j := by
  simp [baseJ, baseRest1, baseRest2, baseRest3, baseRest4, baseRest5,
    encodeBase, unpairB_pairB]

@[simp] theorem baseB_encode (x n L i a j b : List Bool) :
    baseB (encodeBase x n L i a j b) = b := by
  simp [baseB, baseRest1, baseRest2, baseRest3, baseRest4, baseRest5,
    encodeBase, unpairB_pairB]

theorem compatibleFlag_unary (x n L i a j b : List Bool)
    (hn : n.length = Nat.sqrt x.length) (t s : ℕ) :
    compatibleFlag (encodeCell x n L i a j b (un t) (un s)) =
      bflag (baseGood x n L i a j b t s) := by
  have hcell := compatibleFlag_encoded x n L i a j b (un t) (un s) hn
  simpa [baseGood, goodAt, un_length] using hcell

theorem accumulate_unary (x n L i a j b : List Bool)
    (hn : n.length = Nat.sqrt x.length) (t s : ℕ) (ok : Bool) :
    sel (bflag ok) [] (compatibleFlag (encodeCell x n L i a j b (un t) (un s))) =
      bflag (ok && baseGood x n L i a j b t s) := by
  rw [compatibleFlag_unary x n L i a j b hn,
    PEqualNP.Library.SearchHelpers.TwoSat.flag_and]

theorem cursorCodeStep_meaning (x n L i a j b : List Bool)
    (hn : n.length = Nat.sqrt x.length) (q : Cursor) (hrem : 0 < q.remaining) :
    cursorCodeStep (encodeCursorMeaning (encodeBase x n L i a j b) q) =
      encodeCursorMeaning (encodeBase x n L i a j b)
        (cursorStep L.length (baseGood x n L i a j b) q) := by
  rcases q with ⟨qt, qs, qr, qok⟩
  have hacc := accumulate_unary x n L i a j b hn qt qs qok
  have hacc' : sel (bflag qok) []
      (compatibleFlag (encodeCell x n L i a j b
        (List.replicate qt true) (List.replicate qs true))) =
      bflag (qok && baseGood x n L i a j b qt qs) := by
    simpa [un] using hacc
  cases qr with
  | zero => simp at hrem
  | succ r =>
      cases r with
      | zero =>
          simp [cursorCodeStep, encodeCursorMeaning, bitCursorStep, nextOk,
            cellInput, cursorStep, hacc', GraphGeometry.ones_run, un,
            List.replicate_succ]
      | succ r =>
          simp [cursorCodeStep, encodeCursorMeaning, bitCursorStep, nextOk,
            cellInput, cursorStep, hacc', un,
            List.replicate_succ]

theorem cursorStep_remaining_pos (L : ℕ) (good : ℕ → ℕ → Bool)
    (hL : 0 < L) (q : Cursor) (hq : 0 < q.remaining) :
    0 < (cursorStep L good q).remaining := by
  unfold cursorStep
  split <;> simp_all
  omega

theorem cursor_iter_remaining_pos (L m : ℕ) (good : ℕ → ℕ → Bool)
    (hL : 0 < L) (q : Cursor) (hq : 0 < q.remaining) :
    0 < ((cursorStep L good)^[m] q).remaining := by
  induction m with
  | zero => exact hq
  | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact cursorStep_remaining_pos L good hL _ ih

theorem cursorCode_iter_meaning (x n L i a j b : List Bool)
    (hn : n.length = Nat.sqrt x.length) (hL : 0 < L.length)
    (q : Cursor) (hrem : 0 < q.remaining) (m : ℕ) :
    cursorCodeStep^[m] (encodeCursorMeaning (encodeBase x n L i a j b) q) =
      encodeCursorMeaning (encodeBase x n L i a j b)
        ((cursorStep L.length (baseGood x n L i a j b))^[m] q) := by
  induction m with
  | zero => rfl
  | succ m ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      apply cursorCodeStep_meaning x n L i a j b hn
      exact cursor_iter_remaining_pos L.length m (baseGood x n L i a j b)
        hL q hrem

def scanInitialCode (x n L i a j b : List Bool) : List Bool :=
  encodeBitCursor
    ⟨encodeBase x n L i a j b, [], [], GraphGeometry.ones L, [true]⟩

def scanRunCode (x n L i a j b : List Bool) : List Bool :=
  cursorCodeStep^[(mulU L L).length] (scanInitialCode x n L i a j b)

def scanResultFlag (x n L i a j b : List Bool) : List Bool :=
  (decodeBitCursor (scanRunCode x n L i a j b)).ok

theorem scanResultFlag_eq (x n L i a j b : List Bool)
    (hn : n.length = Nat.sqrt x.length) :
    scanResultFlag x n L i a j b =
      bflag (compatibilityScan x n.length L.length
        (value i) (value a) (value j) (value b)) := by
  have hinit : scanInitialCode x n L i a j b =
      encodeCursorMeaning (encodeBase x n L i a j b)
        ⟨0, 0, L.length, true⟩ := by
    simp [scanInitialCode, encodeCursorMeaning, GraphGeometry.ones_run, un, bflag]
  cases hL : L.length with
  | zero =>
      simp [scanResultFlag, scanRunCode, hinit, mulU, hL,
        encodeCursorMeaning, compatibilityScan, scanPairs, bflag]
  | succ l =>
      have hpos : 0 < L.length := by omega
      rw [scanResultFlag, scanRunCode, hinit, mulU, un_length,
        cursorCode_iter_meaning x n L i a j b hn hpos
          ⟨0, 0, L.length, true⟩ hpos (L.length * L.length)]
      rw [show (cursorStep L.length (baseGood x n L i a j b))^[L.length * L.length]
          ⟨0, 0, L.length, true⟩ =
          scanCursor L.length (baseGood x n L i a j b) by rfl]
      simp [encodeCursorMeaning, scanCursor_ok, baseGood, compatibilityScan,
        scanPairs, goodAt, hL]

theorem compatibleFlag_length (w : List Bool) : (compatibleFlag w).length ≤ 1 := by
  unfold compatibleFlag sel
  split <;> simp

theorem nextOk_length (q : BitCursor) : (nextOk q).length ≤ q.ok.length := by
  cases h : q.ok with
  | nil => simp [nextOk, h]
  | cons x xs =>
      have hc := compatibleFlag_length (cellInput q)
      simp only [nextOk, h, sel_cons]
      exact le_trans hc (by simp)

theorem encodeBitCursor_length (q : BitCursor) :
    (encodeBitCursor q).length =
      2 * q.base.length + 2 * q.t.length + 2 * q.s.length +
        2 * q.remaining.length + q.ok.length + 4 := by
  simp [encodeBitCursor, pairB_length]
  omega

theorem bitCursorStep_length (q : BitCursor) :
    (encodeBitCursor (bitCursorStep q)).length ≤
      (encodeBitCursor q).length + 2 * (baseL q.base).length + 2 := by
  have hok := nextOk_length q
  unfold bitCursorStep
  split <;> simp only [encodeBitCursor_length, List.length_cons, List.length_nil,
    List.length_tail, GraphGeometry.ones_length]
  all_goals omega

theorem encode_decodeBitCursor_length (w : List Bool) :
    (encodeBitCursor (decodeBitCursor w)).length ≤ w.length + 4 := by
  have h1 := unpairB_length w
  have h2 := unpairB_length (unpairB w).2
  have h3 := unpairB_length (unpairB (unpairB w).2).2
  have h4 := unpairB_length (unpairB (unpairB (unpairB w).2).2).2
  rw [encodeBitCursor_length]
  simp only [decodeBitCursor]
  omega

def scanMeasure (w : List Bool) : ℕ :=
  2 * (baseL (decodeBitCursor w).base).length + 6

theorem cursorCodeStep_length (w : List Bool) :
    (cursorCodeStep w).length ≤ w.length + scanMeasure w := by
  have hs := bitCursorStep_length (decodeBitCursor w)
  have hc := encode_decodeBitCursor_length w
  simp only [cursorCodeStep, scanMeasure]
  omega

theorem scanMeasure_step (w : List Bool) :
    scanMeasure (cursorCodeStep w) ≤ scanMeasure w := by
  unfold scanMeasure cursorCodeStep
  simp only [decode_encodeBitCursor]
  unfold bitCursorStep
  split <;> simp

theorem scanMeasure_linear (w : List Bool) : scanMeasure w ≤ 8 * w.length + 8 := by
  have h1 := unpairB_length w
  have h2 := unpairB_length (decodeBitCursor w).base
  have h3 := unpairB_length (baseRest1 (decodeBitCursor w).base)
  have h4 := unpairB_length (baseRest2 (decodeBitCursor w).base)
  simp only [scanMeasure, decodeBitCursor, baseL, baseRest1, baseRest2] at h1 h2 h3 h4 ⊢
  omega

private theorem cpt_cursorBase : CPTs (fun w => (decodeBitCursor w).base) :=
  cpt_unpairB1

private theorem cpt_cursorRest1 : CPTs (fun w => (unpairB w).2) :=
  cpt_unpairB2

private theorem cpt_cursorT : CPTs (fun w => (decodeBitCursor w).t) :=
  cpt_unpairB1_1 cpt_cursorRest1

private theorem cpt_cursorRest2 : CPTs (fun w => (unpairB (unpairB w).2).2) :=
  cpt_unpairB2_1 cpt_cursorRest1

private theorem cpt_cursorS : CPTs (fun w => (decodeBitCursor w).s) :=
  cpt_unpairB1_1 cpt_cursorRest2

private theorem cpt_cursorRest3 : CPTs (fun w =>
    (unpairB (unpairB (unpairB w).2).2).2) :=
  cpt_unpairB2_1 cpt_cursorRest2

private theorem cpt_cursorRemaining : CPTs (fun w =>
    (decodeBitCursor w).remaining) :=
  cpt_unpairB1_1 cpt_cursorRest3

private theorem cpt_cursorOk : CPTs (fun w => (decodeBitCursor w).ok) :=
  cpt_unpairB2_1 cpt_cursorRest3

private theorem cpt_baseRest1 : CPTs (fun w =>
    baseRest1 (decodeBitCursor w).base) :=
  cpt_unpairB2_1 cpt_cursorBase

private theorem cpt_baseX : CPTs (fun w => baseX (decodeBitCursor w).base) :=
  cpt_unpairB1_1 cpt_cursorBase

private theorem cpt_baseN : CPTs (fun w => baseN (decodeBitCursor w).base) :=
  cpt_unpairB1_1 cpt_baseRest1

private theorem cpt_baseRest2 : CPTs (fun w =>
    baseRest2 (decodeBitCursor w).base) :=
  cpt_unpairB2_1 cpt_baseRest1

private theorem cpt_baseL : CPTs (fun w => baseL (decodeBitCursor w).base) :=
  cpt_unpairB1_1 cpt_baseRest2

private theorem cpt_baseRest3 : CPTs (fun w =>
    baseRest3 (decodeBitCursor w).base) :=
  cpt_unpairB2_1 cpt_baseRest2

private theorem cpt_baseI : CPTs (fun w => baseI (decodeBitCursor w).base) :=
  cpt_unpairB1_1 cpt_baseRest3

private theorem cpt_baseRest4 : CPTs (fun w =>
    baseRest4 (decodeBitCursor w).base) :=
  cpt_unpairB2_1 cpt_baseRest3

private theorem cpt_baseA : CPTs (fun w => baseA (decodeBitCursor w).base) :=
  cpt_unpairB1_1 cpt_baseRest4

private theorem cpt_baseRest5 : CPTs (fun w =>
    baseRest5 (decodeBitCursor w).base) :=
  cpt_unpairB2_1 cpt_baseRest4

private theorem cpt_baseJ : CPTs (fun w => baseJ (decodeBitCursor w).base) :=
  cpt_unpairB1_1 cpt_baseRest5

private theorem cpt_baseB : CPTs (fun w => baseB (decodeBitCursor w).base) :=
  cpt_unpairB2_1 cpt_baseRest5

private theorem cpt_cellInput : CPTs (fun w => cellInput (decodeBitCursor w)) := by
  have haddress : CPTs (fun w => GraphAddress.encodeRequest
      (baseX (decodeBitCursor w).base) (baseN (decodeBitCursor w).base)
      (baseL (decodeBitCursor w).base) (baseI (decodeBitCursor w).base)
      (baseJ (decodeBitCursor w).base) (decodeBitCursor w).t (decodeBitCursor w).s) :=
    cpt_pairB2 cpt_baseX (cpt_pairB2 cpt_baseN (cpt_pairB2 cpt_baseL
      (cpt_pairB2 cpt_baseI (cpt_pairB2 cpt_baseJ
        (cpt_pairB2 cpt_cursorT cpt_cursorS)))))
  have hcolors : CPTs (fun w => pairB (baseA (decodeBitCursor w).base)
      (baseB (decodeBitCursor w).base)) :=
    cpt_pairB2 cpt_baseA cpt_baseB
  exact PEqualNP.Library.SearchHelpers.TwoSat.cptG
    (cpt_pairB2 haddress hcolors) (fun _ => rfl)

private theorem cpt_nextOk : CPTs (fun w => nextOk (decodeBitCursor w)) := by
  have hgood := cpt_comp cpt_cellInput cpt_compatibleFlag
  exact cpt_sel cpt_cursorOk (cpt_const []) hgood

private theorem cpt_remainingTail : CPTs (fun w =>
    (decodeBitCursor w).remaining.tail) :=
  cpt_comp cpt_cursorRemaining cpt_tail

private theorem cpt_resetClock : CPTs (fun w =>
    GraphGeometry.ones (baseL (decodeBitCursor w).base)) :=
  PEqualNP.Library.SearchHelpers.TwoSat.cptG
    (cpt_comp cpt_baseL GraphGeometry.cpt_ones) (fun _ => rfl)

private theorem cpt_endCursor : CPTs (fun w => encodeBitCursor
    ⟨(decodeBitCursor w).base, true :: (decodeBitCursor w).t, [],
      GraphGeometry.ones (baseL (decodeBitCursor w).base),
      nextOk (decodeBitCursor w)⟩) :=
  cpt_pairB2 cpt_cursorBase
    (cpt_pairB2 (cpt_cons1 true cpt_cursorT)
      (cpt_pairB2 (cpt_const [])
        (cpt_pairB2 cpt_resetClock cpt_nextOk)))

private theorem cpt_continueCursor : CPTs (fun w => encodeBitCursor
    ⟨(decodeBitCursor w).base, (decodeBitCursor w).t,
      true :: (decodeBitCursor w).s, (decodeBitCursor w).remaining.tail,
      nextOk (decodeBitCursor w)⟩) :=
  cpt_pairB2 cpt_cursorBase
    (cpt_pairB2 cpt_cursorT
      (cpt_pairB2 (cpt_cons1 true cpt_cursorS)
        (cpt_pairB2 cpt_remainingTail cpt_nextOk)))

theorem cpt_cursorCodeStep : CPTs cursorCodeStep :=
  PEqualNP.Library.SearchHelpers.TwoSat.cptG
    (cpt_sel cpt_remainingTail cpt_endCursor cpt_continueCursor) (fun _ => by
      unfold cursorCodeStep bitCursorStep sel
      split <;> rfl)

def scanInitialBase (base : List Bool) : List Bool :=
  encodeBitCursor ⟨base, [], [], GraphGeometry.ones (baseL base), [true]⟩

def scanRunBase (base : List Bool) : List Bool :=
  cursorCodeStep^[(mulU (baseL base) (baseL base)).length] (scanInitialBase base)

def scanFlagBase (base : List Bool) : List Bool :=
  (decodeBitCursor (scanRunBase base)).ok

theorem scanFlagBase_eq_scanResult (x n L i a j b : List Bool) :
    scanFlagBase (encodeBase x n L i a j b) =
      scanResultFlag x n L i a j b := by
  unfold scanFlagBase scanRunBase scanInitialBase scanResultFlag scanRunCode scanInitialCode
  rw [baseL_encode]

theorem scanFlagBase_encode (x n L i a j b : List Bool)
    (hn : n.length = Nat.sqrt x.length) :
    scanFlagBase (encodeBase x n L i a j b) =
      bflag (compatibilityScan x n.length L.length
        (value i) (value a) (value j) (value b)) := by
  rw [scanFlagBase_eq_scanResult]
  exact scanResultFlag_eq x n L i a j b hn

private theorem cpt_baseL_input : CPTs baseL := by
  have hrest1 : CPTs baseRest1 := cpt_unpairB2
  have hrest2 : CPTs baseRest2 := cpt_unpairB2_1 hrest1
  exact cpt_unpairB1_1 hrest2

private theorem cpt_onesBaseL : CPTs (fun base => GraphGeometry.ones (baseL base)) :=
  PEqualNP.Library.SearchHelpers.TwoSat.cptG
    (cpt_comp cpt_baseL_input GraphGeometry.cpt_ones) (fun _ => rfl)

theorem cpt_scanRunBase : CPTs scanRunBase := by
  have hclock : CPTs (fun base => mulU (baseL base) (baseL base)) :=
    cpt_mulU2 cpt_baseL_input cpt_baseL_input
  have hinit : CPTs scanInitialBase :=
    cpt_pairB2 cpt_id (cpt_pairB2 (cpt_const [])
      (cpt_pairB2 (cpt_const [])
        (cpt_pairB2 cpt_onesBaseL (cpt_const [true]))))
  exact PEqualNP.Library.SearchHelpers.Tab.StepW.cpt_iterMeasure
    cpt_cursorCodeStep scanMeasure 8 scanMeasure_step cursorCodeStep_length
      scanMeasure_linear hclock hinit

theorem cpt_scanFlagBase : CPTs scanFlagBase := by
  have hrun : CPTs scanRunBase := cpt_scanRunBase
  have hrest1 : CPTs (fun w => (unpairB w).2) := cpt_unpairB2
  have hrest2 : CPTs (fun w => (unpairB (unpairB w).2).2) :=
    cpt_unpairB2_1 hrest1
  have hrest3 : CPTs (fun w => (unpairB (unpairB (unpairB w).2).2).2) :=
    cpt_unpairB2_1 hrest2
  have hok : CPTs (fun w => (decodeBitCursor w).ok) :=
    cpt_unpairB2_1 hrest3
  exact PEqualNP.Library.SearchHelpers.TwoSat.cptG
    (cpt_comp hrun hok) (fun _ => rfl)

end PEqualNP.InterfaceAudit.CompatibilityScan

#print axioms PEqualNP.InterfaceAudit.CompatibilityScan.scanPairs_eq_true_iff
#print axioms PEqualNP.InterfaceAudit.CompatibilityScan.compatibilityScan_eq_true_iff
#print axioms PEqualNP.InterfaceAudit.CompatibilityScan.scanCursor_ok
#print axioms PEqualNP.InterfaceAudit.CompatibilityScan.scanResultFlag_eq
#print axioms PEqualNP.InterfaceAudit.CompatibilityScan.scanFlagBase_encode
#print axioms PEqualNP.InterfaceAudit.CompatibilityScan.cpt_scanFlagBase

