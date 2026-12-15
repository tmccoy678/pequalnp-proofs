import PEqualNP.InterfaceAudit.GraphAddress

/-!
# One graph/color compatibility cell

The bounded `vld` and `cross` scans share one local law: a position pair is
compatible when either its graph bit is false or its two ternary colors differ.
The cell below computes that law from the certified graph eye, two uses of the
same ternary digit body, and the certified numeric comparator.
-/

namespace PEqualNP.InterfaceAudit.CompatibilityCell

open PEqualNP.Library PEqualNP.Library.Machines
open PEqualNP.Library.Universal
open PEqualNP.InterfaceAudit.BinaryDivision
open PEqualNP.InterfaceAudit.BinaryCompare
open PEqualNP.InterfaceAudit.RegenerativeState
open PEqualNP.InterfaceAudit.TernaryDigit

local notation "CPTs" =>
  ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)

def encodeCell (x n L i a j b t s : List Bool) : List Bool :=
  pairB (GraphAddress.encodeRequest x n L i j t s) (pairB a b)

def addressRequest (w : List Bool) : List Bool := (unpairB w).1
def colors (w : List Bool) : List Bool := (unpairB w).2
def aBits (w : List Bool) : List Bool := (unpairB (colors w)).1
def bBits (w : List Bool) : List Bool := (unpairB (colors w)).2

@[simp] theorem addressRequest_encode (x n L i a j b t s : List Bool) :
    addressRequest (encodeCell x n L i a j b t s) =
      GraphAddress.encodeRequest x n L i j t s := by
  simp [addressRequest, encodeCell, unpairB_pairB]

@[simp] theorem aBits_encode (x n L i a j b t s : List Bool) :
    aBits (encodeCell x n L i a j b t s) = a := by
  simp [aBits, colors, encodeCell, unpairB_pairB]

@[simp] theorem bBits_encode (x n L i a j b t s : List Bool) :
    bBits (encodeCell x n L i a j b t s) = b := by
  simp [bBits, colors, encodeCell, unpairB_pairB]

def edgeBit (w : List Bool) : List Bool :=
  GraphAddress.graphBit (addressRequest w)

def edgeFlag (w : List Bool) : List Bool :=
  bflag (positiveBits (edgeBit w))

def leftDigit (w : List Bool) : List Bool :=
  digit (pairB (aBits w) (GraphAddress.tClock (addressRequest w)))

def rightDigit (w : List Bool) : List Bool :=
  digit (pairB (bBits w) (GraphAddress.sClock (addressRequest w)))

def leftLEFlag (w : List Bool) : List Bool :=
  bflag (decide (value (leftDigit w) ≤ value (rightDigit w)))

def rightLEFlag (w : List Bool) : List Bool :=
  bflag (decide (value (rightDigit w) ≤ value (leftDigit w)))

def sameColorFlag (w : List Bool) : List Bool :=
  sel (leftLEFlag w) [] (rightLEFlag w)

def violationFlag (w : List Bool) : List Bool :=
  sel (edgeFlag w) [] (sameColorFlag w)

/-- Nonempty exactly when the current pair satisfies the local compatibility law. -/
def compatibleFlag (w : List Bool) : List Bool :=
  sel (violationFlag w) [true] []

def colorAt (a : List Bool) (t : ℕ) : ℕ :=
  (value a / 3 ^ t) % 3

def compatibleAt (x : List Bool) (n L i a j b t s : ℕ) : Prop :=
  x.getD (GraphAddress.publicIndex n L i j t s) false = true →
    colorAt a.bits t ≠ colorAt b.bits s

theorem leftDigit_value_encoded (x n L i a j b t s : List Bool) :
    value (leftDigit (encodeCell x n L i a j b t s)) =
      (value a / 3 ^ t.length) % 3 := by
  simpa [leftDigit] using digit_value a t

theorem rightDigit_value_encoded (x n L i a j b t s : List Bool) :
    value (rightDigit (encodeCell x n L i a j b t s)) =
      (value b / 3 ^ s.length) % 3 := by
  simpa [rightDigit] using digit_value b s

theorem edgeBit_encoded (x n L i a j b t s : List Bool)
    (hn : n.length = Nat.sqrt x.length) :
    edgeBit (encodeCell x n L i a j b t s) =
      [x.getD (GraphAddress.publicIndex n.length L.length
        (value i) (value j) t.length s.length) false] := by
  simpa [edgeBit] using GraphAddress.graphBit_encoded x n L i j t s hn

theorem edgeFlag_encoded (x n L i a j b t s : List Bool)
    (hn : n.length = Nat.sqrt x.length) :
    edgeFlag (encodeCell x n L i a j b t s) =
      bflag (x.getD (GraphAddress.publicIndex n.length L.length
        (value i) (value j) t.length s.length) false) := by
  rw [edgeFlag, edgeBit_encoded x n L i a j b t s hn]
  cases x.getD (GraphAddress.publicIndex n.length L.length
    (value i) (value j) t.length s.length) false <;>
    rfl

theorem sameColorFlag_eq (w : List Bool) :
    sameColorFlag w = bflag (decide (value (leftDigit w) = value (rightDigit w))) := by
  unfold sameColorFlag leftLEFlag rightLEFlag
  by_cases h : value (leftDigit w) = value (rightDigit w)
  · simp [h, sel, bflag]
  · by_cases hlt : value (leftDigit w) < value (rightDigit w)
    · have hnot : ¬ value (rightDigit w) ≤ value (leftDigit w) := by omega
      simp [h, hlt.le, hnot, sel, bflag]
    · have hgt : value (rightDigit w) < value (leftDigit w) := by omega
      have hnot : ¬ value (leftDigit w) ≤ value (rightDigit w) := by omega
      simp [h, hnot, sel, bflag]

theorem compatibleFlag_encoded (x n L i a j b t s : List Bool)
    (hn : n.length = Nat.sqrt x.length) :
    compatibleFlag (encodeCell x n L i a j b t s) =
      bflag (decide
        (x.getD (GraphAddress.publicIndex n.length L.length
          (value i) (value j) t.length s.length) false = true →
        (value a / 3 ^ t.length) % 3 ≠ (value b / 3 ^ s.length) % 3)) := by
  rw [compatibleFlag, violationFlag,
    edgeFlag_encoded x n L i a j b t s hn, sameColorFlag_eq,
    leftDigit_value_encoded, rightDigit_value_encoded]
  cases hedge : x.getD (GraphAddress.publicIndex n.length L.length
      (value i) (value j) t.length s.length) false <;>
    by_cases hsame : (value a / 3 ^ t.length) % 3 =
      (value b / 3 ^ s.length) % 3 <;>
      simp [hsame, sel, bflag]

private theorem cpt_addressRequest : CPTs addressRequest := cpt_unpairB1
private theorem cpt_colors : CPTs colors := cpt_unpairB2
private theorem cpt_aBits : CPTs aBits := cpt_unpairB1_1 cpt_colors
private theorem cpt_bBits : CPTs bBits := cpt_unpairB2_1 cpt_colors

private theorem cpt_edgeBit : CPTs edgeBit :=
  PEqualNP.Library.SearchHelpers.TwoSat.cptG
    (cpt_comp cpt_addressRequest GraphAddress.cpt_graphBit) (fun _ => rfl)

private theorem cpt_edgeFlag : CPTs edgeFlag :=
  PEqualNP.Library.SearchHelpers.TwoSat.cptG
    (cpt_bitFlag (cpt_comp cpt_edgeBit cpt_positiveBits)) (fun _ => rfl)

private theorem cpt_tClock : CPTs (fun w =>
    GraphAddress.tClock (addressRequest w)) := by
  have hr1 : CPTs GraphAddress.rest1 := cpt_unpairB2
  have hr2 : CPTs GraphAddress.rest2 := cpt_unpairB2_1 hr1
  have hr3 : CPTs GraphAddress.rest3 := cpt_unpairB2_1 hr2
  have hr4 : CPTs GraphAddress.rest4 := cpt_unpairB2_1 hr3
  have hr5 : CPTs GraphAddress.rest5 := cpt_unpairB2_1 hr4
  exact cpt_comp cpt_addressRequest (cpt_unpairB1_1 hr5)

private theorem cpt_sClock : CPTs (fun w =>
    GraphAddress.sClock (addressRequest w)) := by
  have hr1 : CPTs GraphAddress.rest1 := cpt_unpairB2
  have hr2 : CPTs GraphAddress.rest2 := cpt_unpairB2_1 hr1
  have hr3 : CPTs GraphAddress.rest3 := cpt_unpairB2_1 hr2
  have hr4 : CPTs GraphAddress.rest4 := cpt_unpairB2_1 hr3
  have hr5 : CPTs GraphAddress.rest5 := cpt_unpairB2_1 hr4
  exact cpt_comp cpt_addressRequest (cpt_unpairB2_1 hr5)

private theorem cpt_leftDigit : CPTs leftDigit :=
  PEqualNP.Library.SearchHelpers.TwoSat.cptG
    (cpt_comp (cpt_pairB2 cpt_aBits cpt_tClock) cpt_digit) (fun _ => rfl)

private theorem cpt_rightDigit : CPTs rightDigit :=
  PEqualNP.Library.SearchHelpers.TwoSat.cptG
    (cpt_comp (cpt_pairB2 cpt_bBits cpt_sClock) cpt_digit) (fun _ => rfl)

private theorem cpt_leftLEFlag : CPTs leftLEFlag := by
  have hbool := cpt_comp (cpt_pair cpt_leftDigit cpt_rightDigit) cpt_valueLE
  exact PEqualNP.Library.SearchHelpers.TwoSat.cptG
    (cpt_bitFlag hbool) (fun _ => rfl)

private theorem cpt_rightLEFlag : CPTs rightLEFlag := by
  have hbool := cpt_comp (cpt_pair cpt_rightDigit cpt_leftDigit) cpt_valueLE
  exact PEqualNP.Library.SearchHelpers.TwoSat.cptG
    (cpt_bitFlag hbool) (fun _ => rfl)

private theorem cpt_sameColorFlag : CPTs sameColorFlag :=
  cpt_sel cpt_leftLEFlag (cpt_const []) cpt_rightLEFlag

private theorem cpt_violationFlag : CPTs violationFlag :=
  cpt_sel cpt_edgeFlag (cpt_const []) cpt_sameColorFlag

theorem cpt_compatibleFlag : CPTs compatibleFlag :=
  cpt_sel cpt_violationFlag (cpt_const [true]) (cpt_const [])

end PEqualNP.InterfaceAudit.CompatibilityCell

#print axioms PEqualNP.InterfaceAudit.CompatibilityCell.compatibleFlag_encoded
#print axioms PEqualNP.InterfaceAudit.CompatibilityCell.cpt_compatibleFlag

