import PEqualNP.InterfaceAudit.RawLookup
import Mathlib.Data.List.GetD

/-!
# Exact unary graph addressing

The public predicate reads the bit at

`((i * L + t) * n + (j * L + s))`

from the entire explicit source, where `n = Nat.sqrt x.length`. Coordinates
are expanded only up to `x.length`; if one exceeds that cap while `L` is
positive, the public address is already out of range. When `L = 0`, both
coordinate products vanish and no overflow gate is applied.
-/

namespace PEqualNP.InterfaceAudit.GraphAddress

open PEqualNP.Library PEqualNP.Library.Machines
open PEqualNP.Library.Universal
open PEqualNP.InterfaceAudit.BinaryDivision
open PEqualNP.InterfaceAudit.RegenerativeState
open PEqualNP.InterfaceAudit.BoundedUnary
open PEqualNP.InterfaceAudit.RawLookup

local notation "CPTs" =>
  ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)

def encodeRequest (x n L i j t s : List Bool) : List Bool :=
  pairB x (pairB n (pairB L (pairB i (pairB j (pairB t s)))))

def rest1 (w : List Bool) : List Bool := (unpairB w).2
def rest2 (w : List Bool) : List Bool := (unpairB (rest1 w)).2
def rest3 (w : List Bool) : List Bool := (unpairB (rest2 w)).2
def rest4 (w : List Bool) : List Bool := (unpairB (rest3 w)).2
def rest5 (w : List Bool) : List Bool := (unpairB (rest4 w)).2

def sourceBits (w : List Bool) : List Bool := (unpairB w).1
def nClock (w : List Bool) : List Bool := (unpairB (rest1 w)).1
def lClock (w : List Bool) : List Bool := (unpairB (rest2 w)).1
def iBits (w : List Bool) : List Bool := (unpairB (rest3 w)).1
def jBits (w : List Bool) : List Bool := (unpairB (rest4 w)).1
def tClock (w : List Bool) : List Bool := (unpairB (rest5 w)).1
def sClock (w : List Bool) : List Bool := (unpairB (rest5 w)).2

@[simp] theorem sourceBits_encode (x n L i j t s : List Bool) :
    sourceBits (encodeRequest x n L i j t s) = x := by
  simp [sourceBits, encodeRequest, unpairB_pairB]

@[simp] theorem nClock_encode (x n L i j t s : List Bool) :
    nClock (encodeRequest x n L i j t s) = n := by
  simp [nClock, rest1, encodeRequest, unpairB_pairB]

@[simp] theorem lClock_encode (x n L i j t s : List Bool) :
    lClock (encodeRequest x n L i j t s) = L := by
  simp [lClock, rest1, rest2, encodeRequest, unpairB_pairB]

@[simp] theorem iBits_encode (x n L i j t s : List Bool) :
    iBits (encodeRequest x n L i j t s) = i := by
  simp [iBits, rest1, rest2, rest3, encodeRequest, unpairB_pairB]

@[simp] theorem jBits_encode (x n L i j t s : List Bool) :
    jBits (encodeRequest x n L i j t s) = j := by
  simp [jBits, rest1, rest2, rest3, rest4, encodeRequest, unpairB_pairB]

@[simp] theorem tClock_encode (x n L i j t s : List Bool) :
    tClock (encodeRequest x n L i j t s) = t := by
  simp [tClock, rest1, rest2, rest3, rest4, rest5, encodeRequest, unpairB_pairB]

@[simp] theorem sClock_encode (x n L i j t s : List Bool) :
    sClock (encodeRequest x n L i j t s) = s := by
  simp [sClock, rest1, rest2, rest3, rest4, rest5, encodeRequest, unpairB_pairB]

def iCountInput (w : List Bool) : List Bool :=
  pairB (iBits w) (sourceBits w)

def iCountCode (w : List Bool) : List Bool :=
  boundedUnaryCode (iCountInput w)

def jCountInput (w : List Bool) : List Bool :=
  pairB (jBits w) (sourceBits w)

def jCountCode (w : List Bool) : List Bool :=
  boundedUnaryCode (jCountInput w)

def iRemainder (w : List Bool) : List Bool := (unpairB (iCountCode w)).1
def iMarks (w : List Bool) : List Bool := (unpairB (iCountCode w)).2
def jRemainder (w : List Bool) : List Bool := (unpairB (jCountCode w)).1
def jMarks (w : List Bool) : List Bool := (unpairB (jCountCode w)).2

def rowClock (w : List Bool) : List Bool :=
  mulU (iMarks w) (lClock w) ++ tClock w

def columnClock (w : List Bool) : List Bool :=
  mulU (jMarks w) (lClock w) ++ sClock w

def addressClock (w : List Bool) : List Bool :=
  mulU (rowClock w) (nClock w) ++ columnClock w

def iOverflow (w : List Bool) : List Bool :=
  bflag (positiveBits (iRemainder w))

def jOverflow (w : List Bool) : List Bool :=
  bflag (positiveBits (jRemainder w))

/-- Nonempty exactly when the capped address still represents the public one. -/
def usableFlag (w : List Bool) : List Bool :=
  sel (lClock w) [true]
    (sel (iOverflow w) (sel (jOverflow w) [true] []) [])

def graphBit (w : List Bool) : List Bool :=
  sel (usableFlag w) [false]
    (rawLookup (pairB (sourceBits w) (addressClock w)))

def publicIndex (n L i j t s : ℕ) : ℕ :=
  (i * L + t) * n + (j * L + s)

theorem iCount_lengths_encoded (x n L i j t s : List Bool) :
    let w := encodeRequest x n L i j t s
    value (iRemainder w) = value i - x.length ∧
      (iMarks w).length = min (value i) x.length := by
  simpa [iRemainder, iMarks, iCountCode, iCountInput, decodeCount] using
    boundedUnary_lengths i x

theorem jCount_lengths_encoded (x n L i j t s : List Bool) :
    let w := encodeRequest x n L i j t s
    value (jRemainder w) = value j - x.length ∧
      (jMarks w).length = min (value j) x.length := by
  simpa [jRemainder, jMarks, jCountCode, jCountInput, decodeCount] using
    boundedUnary_lengths j x

theorem addressClock_length_encoded (x n L i j t s : List Bool) :
    let w := encodeRequest x n L i j t s
    (addressClock w).length =
      (min (value i) x.length * L.length + t.length) * n.length +
        (min (value j) x.length * L.length + s.length) := by
  let w := encodeRequest x n L i j t s
  have hi := iCount_lengths_encoded x n L i j t s
  have hj := jCount_lengths_encoded x n L i j t s
  simp [addressClock, rowClock, columnClock, mulU, hi.2, hj.2]

theorem positiveBits_false_of_value_zero (w : List Bool) (h : value w = 0) :
    positiveBits w = false := by
  cases hp : positiveBits w with
  | false => rfl
  | true =>
      have := (positiveBits_iff w).mp hp
      omega

theorem iOverflow_encoded (x n L i j t s : List Bool) :
    let w := encodeRequest x n L i j t s
    iOverflow w = bflag (decide (x.length < value i)) := by
  let w := encodeRequest x n L i j t s
  have hi := iCount_lengths_encoded x n L i j t s
  by_cases h : x.length < value i
  · have hp : 0 < value (iRemainder w) := by rw [hi.1]; omega
    have hb : positiveBits (iRemainder w) = true := (positiveBits_iff _).mpr hp
    simp [w, iOverflow, hb, h]
  · have hz : value (iRemainder w) = 0 := by rw [hi.1]; omega
    have hb := positiveBits_false_of_value_zero (iRemainder w) hz
    simp [w, iOverflow, hb, h]

theorem jOverflow_encoded (x n L i j t s : List Bool) :
    let w := encodeRequest x n L i j t s
    jOverflow w = bflag (decide (x.length < value j)) := by
  let w := encodeRequest x n L i j t s
  have hj := jCount_lengths_encoded x n L i j t s
  by_cases h : x.length < value j
  · have hp : 0 < value (jRemainder w) := by rw [hj.1]; omega
    have hb : positiveBits (jRemainder w) = true := (positiveBits_iff _).mpr hp
    simp [w, jOverflow, hb, h]
  · have hz : value (jRemainder w) = 0 := by rw [hj.1]; omega
    have hb := positiveBits_false_of_value_zero (jRemainder w) hz
    simp [w, jOverflow, hb, h]

theorem usableFlag_encoded (x n L i j t s : List Bool) :
    let w := encodeRequest x n L i j t s
    usableFlag w =
      if L = [] ∨ (value i ≤ x.length ∧ value j ≤ x.length) then [true] else [] := by
  dsimp only
  unfold usableFlag
  rw [lClock_encode, iOverflow_encoded, jOverflow_encoded]
  by_cases hL : L = [] <;>
    by_cases hi : value i ≤ x.length <;>
      by_cases hj : value j ≤ x.length <;>
        simp [hL, hi, hj, sel, bflag]

theorem publicIndex_ge_of_i_overflow (x n L i j t s : List Bool)
    (hn : n.length = Nat.sqrt x.length) (hL : 0 < L.length)
    (hi : x.length < value i) :
    x.length ≤ publicIndex n.length L.length (value i) (value j) t.length s.length := by
  by_cases hn0 : n.length = 0
  · have hsqrt : Nat.sqrt x.length = 0 := by rw [← hn, hn0]
    have hx0 : x.length = 0 := Nat.sqrt_eq_zero.mp hsqrt
    simp [hx0]
  · have hnpos : 0 < n.length := Nat.pos_of_ne_zero hn0
    have hiMul : value i ≤ value i * L.length := Nat.le_mul_of_pos_right _ hL
    have hrowMul : value i * L.length + t.length ≤
        (value i * L.length + t.length) * n.length :=
      Nat.le_mul_of_pos_right _ hnpos
    unfold publicIndex
    omega

theorem publicIndex_ge_of_j_overflow (x n L i j t s : List Bool)
    (hL : 0 < L.length) (hj : x.length < value j) :
    x.length ≤ publicIndex n.length L.length (value i) (value j) t.length s.length := by
  have hjMul : value j ≤ value j * L.length := Nat.le_mul_of_pos_right _ hL
  unfold publicIndex
  omega

theorem graphBit_encoded_bounded (x n L i j t s : List Bool)
    (hi : value i ≤ x.length) (hj : value j ≤ x.length) :
    graphBit (encodeRequest x n L i j t s) =
      [x.getD (publicIndex n.length L.length (value i) (value j) t.length s.length) false] := by
  let w := encodeRequest x n L i j t s
  have hv : usableFlag w = [true] := by
    rw [usableFlag_encoded]
    simp [hi, hj]
  unfold graphBit
  rw [sourceBits_encode, hv, sel_cons, rawLookup_pair, addressClock_length_encoded]
  simp [publicIndex, Nat.min_eq_left hi, Nat.min_eq_left hj]

theorem graphBit_encoded (x n L i j t s : List Bool)
    (hn : n.length = Nat.sqrt x.length) :
    graphBit (encodeRequest x n L i j t s) =
      [x.getD (publicIndex n.length L.length (value i) (value j) t.length s.length) false] := by
  let w := encodeRequest x n L i j t s
  by_cases hL : L = []
  · have hv : usableFlag w = [true] := by
      rw [usableFlag_encoded]
      simp [hL]
    unfold graphBit
    rw [sourceBits_encode, hv, sel_cons, rawLookup_pair, addressClock_length_encoded]
    simp [publicIndex, hL]
  · have hLpos : 0 < L.length := List.length_pos_iff_ne_nil.mpr hL
    by_cases hi : value i ≤ x.length
    · by_cases hj : value j ≤ x.length
      · exact graphBit_encoded_bounded x n L i j t s hi hj
      · have hj' : x.length < value j := by omega
        have hv : usableFlag w = [] := by
          rw [usableFlag_encoded]
          simp [hL, hi, hj]
        unfold graphBit
        rw [sourceBits_encode, hv, sel_nil]
        have hout := publicIndex_ge_of_j_overflow x n L i j t s hLpos hj'
        rw [List.getD_eq_default _ _ hout]
    · have hi' : x.length < value i := by omega
      have hv : usableFlag w = [] := by
        rw [usableFlag_encoded]
        simp [hL, hi]
      unfold graphBit
      rw [sourceBits_encode, hv, sel_nil]
      have hout := publicIndex_ge_of_i_overflow x n L i j t s hn hLpos hi'
      rw [List.getD_eq_default _ _ hout]

private theorem cpt_rest1 : CPTs rest1 := cpt_unpairB2
private theorem cpt_sourceBits : CPTs sourceBits := cpt_unpairB1
private theorem cpt_nClock : CPTs nClock := cpt_unpairB1_1 cpt_rest1
private theorem cpt_rest2 : CPTs rest2 := cpt_unpairB2_1 cpt_rest1
private theorem cpt_lClock : CPTs lClock := cpt_unpairB1_1 cpt_rest2
private theorem cpt_rest3 : CPTs rest3 := cpt_unpairB2_1 cpt_rest2
private theorem cpt_iBits : CPTs iBits := cpt_unpairB1_1 cpt_rest3
private theorem cpt_rest4 : CPTs rest4 := cpt_unpairB2_1 cpt_rest3
private theorem cpt_jBits : CPTs jBits := cpt_unpairB1_1 cpt_rest4
private theorem cpt_rest5 : CPTs rest5 := cpt_unpairB2_1 cpt_rest4
private theorem cpt_tClock : CPTs tClock := cpt_unpairB1_1 cpt_rest5
private theorem cpt_sClock : CPTs sClock := cpt_unpairB2_1 cpt_rest5

private theorem cpt_iCountInput : CPTs iCountInput :=
  cpt_pairB2 cpt_iBits cpt_sourceBits

private theorem cpt_jCountInput : CPTs jCountInput :=
  cpt_pairB2 cpt_jBits cpt_sourceBits

private theorem cpt_iCountCode : CPTs iCountCode :=
  PEqualNP.Library.SearchHelpers.TwoSat.cptG
    (cpt_comp cpt_iCountInput cpt_boundedUnaryCode) (fun _ => rfl)

private theorem cpt_jCountCode : CPTs jCountCode :=
  PEqualNP.Library.SearchHelpers.TwoSat.cptG
    (cpt_comp cpt_jCountInput cpt_boundedUnaryCode) (fun _ => rfl)

private theorem cpt_iRemainder : CPTs iRemainder :=
  cpt_unpairB1_1 cpt_iCountCode

private theorem cpt_iMarks : CPTs iMarks :=
  cpt_unpairB2_1 cpt_iCountCode

private theorem cpt_jRemainder : CPTs jRemainder :=
  cpt_unpairB1_1 cpt_jCountCode

private theorem cpt_jMarks : CPTs jMarks :=
  cpt_unpairB2_1 cpt_jCountCode

private theorem cpt_iOverflow : CPTs iOverflow :=
  PEqualNP.Library.SearchHelpers.TwoSat.cptG
    (cpt_bitFlag (cpt_comp cpt_iRemainder cpt_positiveBits)) (fun _ => rfl)

private theorem cpt_jOverflow : CPTs jOverflow :=
  PEqualNP.Library.SearchHelpers.TwoSat.cptG
    (cpt_bitFlag (cpt_comp cpt_jRemainder cpt_positiveBits)) (fun _ => rfl)

private theorem cpt_usableFlag : CPTs usableFlag := by
  have hnoJ : CPTs (fun w => sel (jOverflow w) [true] []) :=
    cpt_sel cpt_jOverflow (cpt_const [true]) (cpt_const [])
  have hnoBoth : CPTs (fun w =>
      sel (iOverflow w) (sel (jOverflow w) [true] []) []) :=
    cpt_sel cpt_iOverflow hnoJ (cpt_const [])
  exact cpt_sel cpt_lClock (cpt_const [true]) hnoBoth

private theorem cpt_rowClock : CPTs rowClock :=
  cpt_app2 (cpt_mulU2 cpt_iMarks cpt_lClock) cpt_tClock

private theorem cpt_columnClock : CPTs columnClock :=
  cpt_app2 (cpt_mulU2 cpt_jMarks cpt_lClock) cpt_sClock

private theorem cpt_addressClock : CPTs addressClock :=
  cpt_app2 (cpt_mulU2 cpt_rowClock cpt_nClock) cpt_columnClock

private theorem cpt_lookupAddress : CPTs (fun w =>
    rawLookup (pairB (sourceBits w) (addressClock w))) :=
  cpt_comp (cpt_pairB2 cpt_sourceBits cpt_addressClock) cpt_rawLookup

theorem cpt_graphBit : CPTs graphBit :=
  cpt_sel cpt_usableFlag (cpt_const [false]) cpt_lookupAddress

end PEqualNP.InterfaceAudit.GraphAddress

#print axioms PEqualNP.InterfaceAudit.GraphAddress.addressClock_length_encoded
#print axioms PEqualNP.InterfaceAudit.GraphAddress.graphBit_encoded
#print axioms PEqualNP.InterfaceAudit.GraphAddress.cpt_graphBit

