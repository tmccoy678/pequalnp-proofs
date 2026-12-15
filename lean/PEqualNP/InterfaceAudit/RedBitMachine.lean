import PEqualNP.InterfaceAudit.CompatibilityBridge

/-!
# Complete indexed `redBit` machine

The coordinator contains no new arithmetic organ. It computes the graph and
base-three clocks, runs the shared scanner twice at self-endpoints and once at
the cross endpoints, compares the two block indices, and combines the four
returned flags into the one public reduction bit.
-/

namespace PEqualNP.InterfaceAudit.RedBitMachine

open PEqualNP.Library PEqualNP.Library.Machines PEqualNP.Library.Universal
open PEqualNP.InterfaceAudit.BinaryDivision
open PEqualNP.InterfaceAudit.BinaryCompare
open PEqualNP.InterfaceAudit.RegenerativeState
open PEqualNP.InterfaceAudit.CoordinatePeel
open PEqualNP.InterfaceAudit.GraphGeometry
open PEqualNP.InterfaceAudit.LogClock
open PEqualNP.InterfaceAudit.CompatibilityScan
open PEqualNP.InterfaceAudit.CompatibilityBridge

local notation "CPTs" =>
  ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)

def rest1 (w : List Bool) : List Bool := (unpairB w).2
def rest2 (w : List Bool) : List Bool := (unpairB (rest1 w)).2
def rest3 (w : List Bool) : List Bool := (unpairB (rest2 w)).2
def rest4 (w : List Bool) : List Bool := (unpairB (rest3 w)).2

def kField (w : List Bool) : List Bool := (unpairB w).1
def iField (w : List Bool) : List Bool := (unpairB (rest1 w)).1
def aField (w : List Bool) : List Bool := (unpairB (rest2 w)).1
def jField (w : List Bool) : List Bool := (unpairB (rest3 w)).1
def bField (w : List Bool) : List Bool := (unpairB (rest4 w)).1
def xField (w : List Bool) : List Bool := (unpairB (rest4 w)).2

@[simp] theorem kField_encodePeel (k : List Bool) (c : BitCoordinates) (x : List Bool) :
    kField (encodePeel k c x) = k := by
  simp [kField, encodePeel, unpairB_pairB]

@[simp] theorem iField_encodePeel (k : List Bool) (c : BitCoordinates) (x : List Bool) :
    iField (encodePeel k c x) = c.i := by
  simp [iField, rest1, encodePeel, unpairB_pairB]

@[simp] theorem aField_encodePeel (k : List Bool) (c : BitCoordinates) (x : List Bool) :
    aField (encodePeel k c x) = c.a := by
  simp [aField, rest1, rest2, encodePeel, unpairB_pairB]

@[simp] theorem jField_encodePeel (k : List Bool) (c : BitCoordinates) (x : List Bool) :
    jField (encodePeel k c x) = c.j := by
  simp [jField, rest1, rest2, rest3, encodePeel, unpairB_pairB]

@[simp] theorem bField_encodePeel (k : List Bool) (c : BitCoordinates) (x : List Bool) :
    bField (encodePeel k c x) = c.b := by
  simp [bField, rest1, rest2, rest3, rest4, encodePeel, unpairB_pairB]

@[simp] theorem xField_encodePeel (k : List Bool) (c : BitCoordinates) (x : List Bool) :
    xField (encodePeel k c x) = x := by
  simp [xField, rest1, rest2, rest3, rest4, encodePeel, unpairB_pairB]

def nField (w : List Bool) : List Bool := sqrtClockBits (xField w)
def lField (w : List Bool) : List Bool := logClockBits (kField w)

def leftBase (w : List Bool) : List Bool :=
  encodeBase (xField w) (nField w) (lField w)
    (iField w) (aField w) (iField w) (aField w)

def rightBase (w : List Bool) : List Bool :=
  encodeBase (xField w) (nField w) (lField w)
    (jField w) (bField w) (jField w) (bField w)

def crossBase (w : List Bool) : List Bool :=
  encodeBase (xField w) (nField w) (lField w)
    (iField w) (aField w) (jField w) (bField w)

def leftValidFlag (w : List Bool) : List Bool := scanFlagBase (leftBase w)
def rightValidFlag (w : List Bool) : List Bool := scanFlagBase (rightBase w)
def crossFlag (w : List Bool) : List Bool := scanFlagBase (crossBase w)

def iLEFlag (w : List Bool) : List Bool :=
  bflag (decide (value (iField w) ≤ value (jField w)))

def jLEFlag (w : List Bool) : List Bool :=
  bflag (decide (value (jField w) ≤ value (iField w)))

def sameIndexFlag (w : List Bool) : List Bool :=
  sel (iLEFlag w) [] (jLEFlag w)

def relationFlag (w : List Bool) : List Bool :=
  sel (sameIndexFlag w) (crossFlag w) [true]

def allValidFlag (w : List Bool) : List Bool :=
  sel (leftValidFlag w) [] (sel (rightValidFlag w) [] (relationFlag w))

def coreBit (w : List Bool) : List Bool :=
  sel (allValidFlag w) [false] [true]

def coreSemantic (w : List Bool) : Bool :=
  decide (Red.vldFin (xField w, value (kField w)) (lField w).length
      (value (iField w)) (value (aField w)) ∧
    Red.vldFin (xField w, value (kField w)) (lField w).length
      (value (jField w)) (value (bField w)) ∧
    (value (iField w) = value (jField w) ∨
      Red.crossFin (xField w, value (kField w)) (lField w).length
        (nField w).length (value (iField w)) (value (aField w))
        (value (jField w)) (value (bField w))))

theorem leftValidFlag_eq (w : List Bool) :
    leftValidFlag w = bflag (decide
      (Red.vldFin (xField w, value (kField w)) (lField w).length
        (value (iField w)) (value (aField w)))) := by
  exact scanFlag_vldFin (xField w) (nField w) (lField w)
    (iField w) (aField w) (value (kField w)) (sqrtClockBits_length (xField w))

theorem rightValidFlag_eq (w : List Bool) :
    rightValidFlag w = bflag (decide
      (Red.vldFin (xField w, value (kField w)) (lField w).length
        (value (jField w)) (value (bField w)))) := by
  exact scanFlag_vldFin (xField w) (nField w) (lField w)
    (jField w) (bField w) (value (kField w)) (sqrtClockBits_length (xField w))

theorem crossFlag_eq (w : List Bool) :
    crossFlag w = bflag (decide
      (Red.crossFin (xField w, value (kField w)) (lField w).length
        (nField w).length (value (iField w)) (value (aField w))
        (value (jField w)) (value (bField w)))) := by
  exact scanFlag_crossFin (xField w) (nField w) (lField w)
    (iField w) (aField w) (jField w) (bField w) (value (kField w))
      (sqrtClockBits_length (xField w))

theorem sameIndexFlag_eq (w : List Bool) :
    sameIndexFlag w = bflag (decide (value (iField w) = value (jField w))) := by
  unfold sameIndexFlag iLEFlag jLEFlag
  by_cases h : value (iField w) = value (jField w)
  · simp [h, sel, bflag]
  · by_cases hlt : value (iField w) < value (jField w)
    · have hnot : ¬ value (jField w) ≤ value (iField w) := by omega
      simp [h, hlt.le, hnot, sel, bflag]
    · have hnot : ¬ value (iField w) ≤ value (jField w) := by omega
      simp [h, hnot, sel, bflag]

theorem relationFlag_eq (w : List Bool) :
    relationFlag w = bflag (decide
      (value (iField w) = value (jField w) ∨
        Red.crossFin (xField w, value (kField w)) (lField w).length
          (nField w).length (value (iField w)) (value (aField w))
          (value (jField w)) (value (bField w)))) := by
  rw [relationFlag, sameIndexFlag_eq, crossFlag_eq]
  by_cases heq : value (iField w) = value (jField w) <;>
    by_cases hcross : Red.crossFin (xField w, value (kField w)) (lField w).length
      (nField w).length (value (iField w)) (value (aField w))
      (value (jField w)) (value (bField w)) <;>
      simp [heq, hcross, sel, bflag]

theorem allValidFlag_eq (w : List Bool) :
    allValidFlag w = bflag (coreSemantic w) := by
  rw [allValidFlag, leftValidFlag_eq, rightValidFlag_eq, relationFlag_eq]
  unfold coreSemantic
  by_cases hl : Red.vldFin (xField w, value (kField w)) (lField w).length
      (value (iField w)) (value (aField w)) <;>
    by_cases hr : Red.vldFin (xField w, value (kField w)) (lField w).length
      (value (jField w)) (value (bField w)) <;>
      by_cases hrel : value (iField w) = value (jField w) ∨
        Red.crossFin (xField w, value (kField w)) (lField w).length
          (nField w).length (value (iField w)) (value (aField w))
          (value (jField w)) (value (bField w)) <;>
        simp [hl, hr, hrel, sel, bflag]

theorem coreBit_eq (w : List Bool) : coreBit w = [coreSemantic w] := by
  rw [coreBit, allValidFlag_eq]
  cases coreSemantic w <;> simp [sel, bflag]

theorem coreSemantic_encodePeel (k idx : List Bool) (x : List Bool)
    (hpos : 0 < value k) :
    coreSemantic (encodePeel k (peelBits k idx) x) =
      Red.redBit (x, value k) (value idx) := by
  have hc := peelBits_hub k idx hpos
  have hi := congrArg Coordinates.i hc
  have ha := congrArg Coordinates.a hc
  have hj := congrArg Coordinates.j hc
  have hb := congrArg Coordinates.b hc
  simp [values, hubCoordinates] at hi ha hj hb
  have hmod : value idx % (value k * value k) % value k = value idx % value k :=
    Nat.mod_mod_of_dvd _ ⟨value k, rfl⟩
  unfold coreSemantic Red.redBit
  simp only [kField_encodePeel, iField_encodePeel, aField_encodePeel,
    jField_encodePeel, bField_encodePeel, xField_encodePeel,
    lField, nField, logClockBits_length, sqrtClockBits_length]
  rw [hi, ha, hj, hb, hmod]

theorem coreBit_encodePeel (k idx : List Bool) (x : List Bool)
    (hpos : 0 < value k) :
    coreBit (encodePeel k (peelBits k idx) x) =
      [Red.redBit (x, value k) (value idx)] := by
  rw [coreBit_eq, coreSemantic_encodePeel k idx x hpos]

private theorem cpt_rest1 : CPTs rest1 := cpt_unpairB2
private theorem cpt_kField : CPTs kField := cpt_unpairB1
private theorem cpt_iField : CPTs iField := cpt_unpairB1_1 cpt_rest1
private theorem cpt_rest2 : CPTs rest2 := cpt_unpairB2_1 cpt_rest1
private theorem cpt_aField : CPTs aField := cpt_unpairB1_1 cpt_rest2
private theorem cpt_rest3 : CPTs rest3 := cpt_unpairB2_1 cpt_rest2
private theorem cpt_jField : CPTs jField := cpt_unpairB1_1 cpt_rest3
private theorem cpt_rest4 : CPTs rest4 := cpt_unpairB2_1 cpt_rest3
private theorem cpt_bField : CPTs bField := cpt_unpairB1_1 cpt_rest4
private theorem cpt_xField : CPTs xField := cpt_unpairB2_1 cpt_rest4

private theorem cpt_nField : CPTs nField :=
  PEqualNP.Library.SearchHelpers.TwoSat.cptG
    (cpt_comp cpt_xField cpt_sqrtClockBits) (fun _ => rfl)

private theorem cpt_lField : CPTs lField :=
  PEqualNP.Library.SearchHelpers.TwoSat.cptG
    (cpt_comp cpt_kField cpt_logClockBits) (fun _ => rfl)

private theorem cpt_leftBase : CPTs leftBase :=
  cpt_pairB2 cpt_xField (cpt_pairB2 cpt_nField (cpt_pairB2 cpt_lField
    (cpt_pairB2 cpt_iField (cpt_pairB2 cpt_aField
      (cpt_pairB2 cpt_iField cpt_aField)))))

private theorem cpt_rightBase : CPTs rightBase :=
  cpt_pairB2 cpt_xField (cpt_pairB2 cpt_nField (cpt_pairB2 cpt_lField
    (cpt_pairB2 cpt_jField (cpt_pairB2 cpt_bField
      (cpt_pairB2 cpt_jField cpt_bField)))))

private theorem cpt_crossBase : CPTs crossBase :=
  cpt_pairB2 cpt_xField (cpt_pairB2 cpt_nField (cpt_pairB2 cpt_lField
    (cpt_pairB2 cpt_iField (cpt_pairB2 cpt_aField
      (cpt_pairB2 cpt_jField cpt_bField)))))

private theorem cpt_leftValidFlag : CPTs leftValidFlag :=
  PEqualNP.Library.SearchHelpers.TwoSat.cptG
    (cpt_comp cpt_leftBase cpt_scanFlagBase) (fun _ => rfl)

private theorem cpt_rightValidFlag : CPTs rightValidFlag :=
  PEqualNP.Library.SearchHelpers.TwoSat.cptG
    (cpt_comp cpt_rightBase cpt_scanFlagBase) (fun _ => rfl)

private theorem cpt_crossFlag : CPTs crossFlag :=
  PEqualNP.Library.SearchHelpers.TwoSat.cptG
    (cpt_comp cpt_crossBase cpt_scanFlagBase) (fun _ => rfl)

private theorem cpt_iLEFlag : CPTs iLEFlag := by
  have hbool := cpt_comp (cpt_pair cpt_iField cpt_jField) cpt_valueLE
  exact PEqualNP.Library.SearchHelpers.TwoSat.cptG
    (cpt_bitFlag hbool) (fun _ => rfl)

private theorem cpt_jLEFlag : CPTs jLEFlag := by
  have hbool := cpt_comp (cpt_pair cpt_jField cpt_iField) cpt_valueLE
  exact PEqualNP.Library.SearchHelpers.TwoSat.cptG
    (cpt_bitFlag hbool) (fun _ => rfl)

private theorem cpt_sameIndexFlag : CPTs sameIndexFlag :=
  cpt_sel cpt_iLEFlag (cpt_const []) cpt_jLEFlag

private theorem cpt_relationFlag : CPTs relationFlag :=
  cpt_sel cpt_sameIndexFlag cpt_crossFlag (cpt_const [true])

private theorem cpt_allValidFlag : CPTs allValidFlag :=
  cpt_sel cpt_leftValidFlag (cpt_const [])
    (cpt_sel cpt_rightValidFlag (cpt_const []) cpt_relationFlag)

theorem cpt_coreBit : CPTs coreBit :=
  cpt_sel cpt_allValidFlag (cpt_const [false]) (cpt_const [true])

def parsedCode (w : List Bool) : List Bool := EncodeNatParser.parseQuery w
def parsedK (w : List Bool) : List Bool := (unpairB (parsedCode w)).1
def kPositiveFlag (w : List Bool) : List Bool := bflag (positiveBits (parsedK w))
def coreQuery (w : List Bool) : List Bool := coreBit (queryCode w)

def redBitMachine (w : List Bool) : List Bool :=
  sel (kPositiveFlag w) [true] (coreQuery w)

theorem redBitMachine_encoded (k idx : ℕ) (x : List Bool) :
    redBitMachine (Red.encodeRedBitQuery ((x, k), idx)) =
      [Red.redBit (x, k) idx] := by
  by_cases hk : k = 0
  · subst k
    change redBitMachine
      (PEqualNP.CircuitLowerBounds.encodeNat 0 ++
        PEqualNP.CircuitLowerBounds.encodeNat idx ++ x) = _
    have hparse := EncodeNatParser.parseQuery_encoded 0 idx x
    have hflag : kPositiveFlag
        (PEqualNP.CircuitLowerBounds.encodeNat 0 ++
          PEqualNP.CircuitLowerBounds.encodeNat idx ++ x) = [] := by
      unfold kPositiveFlag parsedK parsedCode
      rw [hparse, unpairB_pairB]
      rfl
    rw [redBitMachine, hflag, sel_nil, Red.redBit_zero]
  · have hkpos : 0 < k := Nat.pos_of_ne_zero hk
    have hp : positiveBits k.bits = true :=
      (positiveBits_iff k.bits).mpr (by rw [value_bits]; exact hkpos)
    unfold redBitMachine kPositiveFlag parsedK parsedCode coreQuery
    rw [Red.encodeRedBitQuery, EncodeNatParser.parseQuery_encoded]
    simp only [unpairB_pairB, hp, bflag]
    rw [queryCode_encoded, coreBit_encodePeel]
    · simp [value_bits]
    · rw [value_bits]
      exact hkpos

private theorem cpt_parsedCode : CPTs parsedCode := EncodeNatParser.cpt_parseQuery
private theorem cpt_parsedK : CPTs parsedK := cpt_unpairB1_1 cpt_parsedCode

private theorem cpt_kPositiveFlag : CPTs kPositiveFlag :=
  PEqualNP.Library.SearchHelpers.TwoSat.cptG
    (cpt_bitFlag (cpt_comp cpt_parsedK cpt_positiveBits)) (fun _ => rfl)

private theorem cpt_coreQuery : CPTs coreQuery :=
  PEqualNP.Library.SearchHelpers.TwoSat.cptG
    (cpt_comp cpt_queryCode cpt_coreBit) (fun _ => rfl)

theorem cpt_redBitMachine : CPTs redBitMachine :=
  cpt_sel cpt_kPositiveFlag (cpt_const [true]) cpt_coreQuery

end PEqualNP.InterfaceAudit.RedBitMachine

#print axioms PEqualNP.InterfaceAudit.RedBitMachine.coreBit_encodePeel
#print axioms PEqualNP.InterfaceAudit.RedBitMachine.redBitMachine_encoded
#print axioms PEqualNP.InterfaceAudit.RedBitMachine.cpt_redBitMachine

