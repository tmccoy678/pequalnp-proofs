import PEqualNP.InterfaceAudit.RegenerativeState

/-!
# Finite-state parser for `encodeNat`

`encodeNat` writes each little-endian digit as `true, bit` and terminates the
number with `false`. Two literal finite-state transducers recover the digit
body and the untouched suffix. Their composition parses the two natural
headers of an indexed `redBit` query without using arithmetic.
-/

namespace PEqualNP.InterfaceAudit.EncodeNatParser

open PEqualNP.Library PEqualNP.Library.Machines
open PEqualNP.Library.Universal
open PEqualNP.CircuitLowerBounds

local notation "CPTs" =>
  ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)

inductive Phase where
  | marker | digit | suffix
  deriving DecidableEq

instance : Fintype Phase :=
  Fintype.ofList [.marker, .digit, .suffix] (fun q => by cases q <;> simp)

def next : Phase → Bool → Phase
  | .marker, true => .digit
  | .marker, false => .suffix
  | .digit, _ => .marker
  | .suffix, _ => .suffix

/-- Emit only completed digit positions. -/
def digitD (q : Phase) (b : Bool) : Phase × Option Bool :=
  (next q b, if q = .digit then some b else none)

/-- Emit only symbols strictly after the first complete number code. -/
def suffixD (q : Phase) (b : Bool) : Phase × Option Bool :=
  (next q b, if q = .suffix then some b else none)

def readBits (w : List Bool) : List Bool :=
  fstRun digitD (fun _ => none) .marker w

def dropNat (w : List Bool) : List Bool :=
  fstRun suffixD (fun _ => none) .marker w

theorem cpt_readBits : CPTs readBits :=
  fst_polyTime _ _ _ digitD (fun _ => none) .marker (fun _ => rfl)

theorem cpt_dropNat : CPTs dropNat :=
  fst_polyTime _ _ _ suffixD (fun _ => none) .marker (fun _ => rfl)

private theorem read_suffix (w : List Bool) :
    fstRun digitD (fun _ => none) .suffix w = [] := by
  induction w with
  | nil => rfl
  | cons b w ih => simp [fstRun, digitD, next, ih]

private theorem drop_suffix (w : List Bool) :
    fstRun suffixD (fun _ => none) .suffix w = w := by
  induction w with
  | nil => rfl
  | cons b w ih => simp [fstRun, suffixD, next, ih]

def delimited (bits : List Bool) : List Bool :=
  bits.flatMap (fun b => [true, b]) ++ [false]

theorem split_delimited (bits suffix : List Bool) :
    readBits (delimited bits ++ suffix) = bits ∧
      dropNat (delimited bits ++ suffix) = suffix := by
  induction bits with
  | nil =>
    simp [delimited, readBits, dropNat, fstRun, digitD, suffixD, next,
      read_suffix, drop_suffix]
  | cons b bits ih =>
    simpa [delimited, readBits, dropNat, fstRun, digitD, suffixD, next] using ih

theorem split_encodeNat (n : ℕ) (suffix : List Bool) :
    readBits (encodeNat n ++ suffix) = n.bits ∧
      dropNat (encodeNat n ++ suffix) = suffix := by
  exact split_delimited n.bits suffix

def rest1 (w : List Bool) : List Bool := dropNat w
def rest2 (w : List Bool) : List Bool := dropNat (rest1 w)

/-- Parsed shape: raw little-endian `k`, raw little-endian index, source body. -/
def parseQuery (w : List Bool) : List Bool :=
  pairB (readBits w) (pairB (readBits (rest1 w)) (rest2 w))

theorem parseQuery_encoded (k idx : ℕ) (x : List Bool) :
    parseQuery (encodeNat k ++ encodeNat idx ++ x) =
      pairB k.bits (pairB idx.bits x) := by
  have hk := split_encodeNat k (encodeNat idx ++ x)
  have hi := split_encodeNat idx x
  simp [parseQuery, rest1, rest2, hk.1, hk.2, hi.1, hi.2]

theorem cpt_parseQuery : CPTs parseQuery := by
  have hrest1 : CPTs rest1 := cpt_dropNat
  have hrest2 : CPTs rest2 := by
    change CPTs (fun w => dropNat (rest1 w))
    exact cpt_comp hrest1 cpt_dropNat
  have hidx : CPTs (fun w => readBits (rest1 w)) := cpt_comp hrest1 cpt_readBits
  exact cpt_pairB2 cpt_readBits (cpt_pairB2 hidx hrest2)

end PEqualNP.InterfaceAudit.EncodeNatParser

#print axioms PEqualNP.InterfaceAudit.EncodeNatParser.split_encodeNat
#print axioms PEqualNP.InterfaceAudit.EncodeNatParser.parseQuery_encoded
#print axioms PEqualNP.InterfaceAudit.EncodeNatParser.cpt_parseQuery

