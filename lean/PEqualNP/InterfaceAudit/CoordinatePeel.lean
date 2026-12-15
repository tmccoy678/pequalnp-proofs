import PEqualNP.InterfaceAudit.EncodeNatParser

/-!
# Base-`k` coordinate peeling

The public reduction presents one index through a `k * k` quotient and
remainder. Three ordinary divisions by `k` expose the same four base-`k`
digits without constructing `k * k`:

`idx = (((i * k + a) * k + j) * k + b)`.
-/

namespace PEqualNP.InterfaceAudit.CoordinatePeel

open PEqualNP.Library PEqualNP.Library.Machines
open PEqualNP.Library.Universal
open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity.Helpers.Machines
open PEqualNP.InterfaceAudit.BinaryDivision
open PEqualNP.InterfaceAudit.RegenerativeState
open PEqualNP.InterfaceAudit.EncodeNatParser

local notation "CPTs" =>
  ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)

structure Coordinates where
  i : ℕ
  a : ℕ
  j : ℕ
  b : ℕ
  deriving DecidableEq, Repr

theorem coordinates_ext (x y : Coordinates) (hi : x.i = y.i) (ha : x.a = y.a)
    (hj : x.j = y.j) (hb : x.b = y.b) : x = y := by
  cases x with
  | mk xi xa xj xb =>
    cases y with
    | mk yi ya yj yb => simp_all

/-- The coordinate equations in the public closest-check reduction. -/
def hubCoordinates (k idx : ℕ) : Coordinates :=
  let u := idx / (k * k)
  let v := idx % (k * k)
  ⟨u / k, u % k, v / k, v % k⟩

/-- The same coordinates obtained as successive base-`k` digits. -/
def peeled (k idx : ℕ) : Coordinates :=
  let q1 := idx / k
  let b := idx % k
  let q2 := q1 / k
  let j := q1 % k
  let i := q2 / k
  let a := q2 % k
  ⟨i, a, j, b⟩

theorem peeled_eq_hub (k idx : ℕ) : peeled k idx = hubCoordinates k idx := by
  apply coordinates_ext
  · simp [peeled, hubCoordinates, Nat.div_div_eq_div_mul, Nat.mul_assoc]
  · simp [peeled, hubCoordinates, Nat.div_div_eq_div_mul]
  · exact (Nat.mod_mul_right_div_self idx k k).symm
  · exact (Nat.mod_mul_right_mod idx k k).symm

theorem div_mul_add_mod (m k : ℕ) : m / k * k + m % k = m := by
  simpa [Nat.mul_comm] using Nat.div_add_mod m k

/-- Peeling and row-major flattening are exact inverses. -/
def flatten (k : ℕ) (c : Coordinates) : ℕ :=
  ((c.i * k + c.a) * k + c.j) * k + c.b

theorem flatten_peeled (k idx : ℕ) : flatten k (peeled k idx) = idx := by
  simp [flatten, peeled, div_mul_add_mod]

/-- The `k ^ 4` range guard is the one remaining high digit check. -/
theorem index_lt_pow4_iff_i_lt (k idx : ℕ) (hpos : 0 < k) :
    idx < k ^ 4 ↔ (peeled k idx).i < k := by
  have hden : 0 < k * k * k := by positivity
  calc
    idx < k ^ 4 ↔ idx < k * (k * k * k) := by ring_nf
    _ ↔ idx / (k * k * k) < k := (Nat.div_lt_iff_lt_mul hden).symm
    _ ↔ (peeled k idx).i < k := by
      simp [peeled, Nat.div_div_eq_div_mul, Nat.mul_assoc]

theorem peeled_coordinates_lt (k idx : ℕ) (hpos : 0 < k) (hidx : idx < k ^ 4) :
    let c := peeled k idx
    c.i < k ∧ c.a < k ∧ c.j < k ∧ c.b < k := by
  have hi := (index_lt_pow4_iff_i_lt k idx hpos).mp hidx
  exact ⟨hi, Nat.mod_lt _ hpos, Nat.mod_lt _ hpos, Nat.mod_lt _ hpos⟩

structure BitCoordinates where
  i : List Bool
  a : List Bool
  j : List Bool
  b : List Bool
  deriving DecidableEq, Repr

def values (c : BitCoordinates) : Coordinates :=
  ⟨value c.i, value c.a, value c.j, value c.b⟩

def peelBits (k idx : List Bool) : BitCoordinates :=
  let d1 := divisionResult (idx, k)
  let d2 := divisionResult (d1.1, k)
  let d3 := divisionResult (d2.1, k)
  ⟨d3.1, d3.2, d2.2, d1.2⟩

theorem peelBits_values (k idx : List Bool) (hpos : 0 < value k) :
    values (peelBits k idx) = peeled (value k) (value idx) := by
  let d1 := divisionResult (idx, k)
  let d2 := divisionResult (d1.1, k)
  let d3 := divisionResult (d2.1, k)
  have h1 : value d1.1 = value idx / value k ∧
      value d1.2 = value idx % value k := by
    exact divisionResult_spec (idx, k) hpos
  have h2 : value d2.1 = value d1.1 / value k ∧
      value d2.2 = value d1.1 % value k := by
    exact divisionResult_spec (d1.1, k) hpos
  have h3 : value d3.1 = value d2.1 / value k ∧
      value d3.2 = value d2.1 % value k := by
    exact divisionResult_spec (d2.1, k) hpos
  have hpeel : peelBits k idx = ⟨d3.1, d3.2, d2.2, d1.2⟩ := rfl
  have hi : value d3.1 = value idx / value k / value k / value k := by
    calc
      value d3.1 = value d2.1 / value k := h3.1
      _ = value d1.1 / value k / value k := by rw [h2.1]
      _ = value idx / value k / value k / value k := by rw [h1.1]
  have ha : value d3.2 = value idx / value k / value k % value k := by
    calc
      value d3.2 = value d2.1 % value k := h3.2
      _ = value d1.1 / value k % value k := by rw [h2.1]
      _ = value idx / value k / value k % value k := by rw [h1.1]
  have hj : value d2.2 = value idx / value k % value k := by
    calc
      value d2.2 = value d1.1 % value k := h2.2
      _ = value idx / value k % value k := by rw [h1.1]
  have hb : value d1.2 = value idx % value k := h1.2
  rw [hpeel]
  exact coordinates_ext _ _ hi ha hj hb

theorem peelBits_hub (k idx : List Bool) (hpos : 0 < value k) :
    values (peelBits k idx) = hubCoordinates (value k) (value idx) := by
  rw [peelBits_values k idx hpos, peeled_eq_hub]

def kBits (w : List Bool) : List Bool := (unpairB w).1
def idxBits (w : List Bool) : List Bool := (unpairB (unpairB w).2).1
def sourceBits (w : List Bool) : List Bool := (unpairB (unpairB w).2).2

def firstReturn (w : List Bool) : List Bool × List Bool :=
  divisionResult (idxBits w, kBits w)

def secondReturn (w : List Bool) : List Bool × List Bool :=
  divisionResult ((firstReturn w).1, kBits w)

def thirdReturn (w : List Bool) : List Bool × List Bool :=
  divisionResult ((secondReturn w).1, kBits w)

def peeledCodeCoordinates (w : List Bool) : BitCoordinates :=
  ⟨(thirdReturn w).1, (thirdReturn w).2, (secondReturn w).2, (firstReturn w).2⟩

def encodePeel (k : List Bool) (c : BitCoordinates) (x : List Bool) : List Bool :=
  pairB k (pairB c.i (pairB c.a (pairB c.j (pairB c.b x))))

def peelCode (w : List Bool) : List Bool :=
  encodePeel (kBits w) (peeledCodeCoordinates w) (sourceBits w)

theorem cpt_peelCode : CPTs peelCode := by
  have hk : CPTs kBits := cpt_unpairB1
  have hrest : CPTs (fun w => (unpairB w).2) := cpt_unpairB2
  have hidx : CPTs idxBits := cpt_unpairB1_1 hrest
  have hx : CPTs sourceBits := cpt_unpairB2_1 hrest
  have hd1 : ComputableInPolyTime (fun w : List Bool => w) encodePair firstReturn :=
    PEqualNP.Library.SearchHelpers.TwoSat.cptG
      (cpt_comp (cpt_pair hidx hk) cpt_divisionResult) (fun _ => rfl)
  have hq1 : CPTs (fun w => (firstReturn w).1) := cpt_comp hd1 cpt_fst
  have hb : CPTs (fun w => (firstReturn w).2) := cpt_comp hd1 cpt_snd
  have hd2 : ComputableInPolyTime (fun w : List Bool => w) encodePair secondReturn :=
    PEqualNP.Library.SearchHelpers.TwoSat.cptG
      (cpt_comp (cpt_pair hq1 hk) cpt_divisionResult) (fun _ => rfl)
  have hq2 : CPTs (fun w => (secondReturn w).1) := cpt_comp hd2 cpt_fst
  have hj : CPTs (fun w => (secondReturn w).2) := cpt_comp hd2 cpt_snd
  have hd3 : ComputableInPolyTime (fun w : List Bool => w) encodePair thirdReturn :=
    PEqualNP.Library.SearchHelpers.TwoSat.cptG
      (cpt_comp (cpt_pair hq2 hk) cpt_divisionResult) (fun _ => rfl)
  have hi : CPTs (fun w => (thirdReturn w).1) := cpt_comp hd3 cpt_fst
  have ha : CPTs (fun w => (thirdReturn w).2) := cpt_comp hd3 cpt_snd
  exact PEqualNP.Library.SearchHelpers.TwoSat.cptG
    (cpt_pairB2 hk (cpt_pairB2 hi (cpt_pairB2 ha (cpt_pairB2 hj (cpt_pairB2 hb hx)))))
    (fun _ => rfl)

def queryCode (w : List Bool) : List Bool := peelCode (parseQuery w)

theorem cpt_queryCode : CPTs queryCode := by
  change CPTs (fun w => peelCode (parseQuery w))
  exact cpt_comp cpt_parseQuery cpt_peelCode

theorem queryCode_encoded (k idx : ℕ) (x : List Bool) :
    queryCode (encodeNat k ++ encodeNat idx ++ x) =
      encodePeel k.bits (peelBits k.bits idx.bits) x := by
  unfold queryCode
  rw [parseQuery_encoded k idx x]
  simp [peelCode, peeledCodeCoordinates, firstReturn, secondReturn, thirdReturn, peelBits,
    kBits, idxBits, sourceBits, encodePeel, unpairB_pairB]

end PEqualNP.InterfaceAudit.CoordinatePeel

#print axioms PEqualNP.InterfaceAudit.CoordinatePeel.peeled_eq_hub
#print axioms PEqualNP.InterfaceAudit.CoordinatePeel.flatten_peeled
#print axioms PEqualNP.InterfaceAudit.CoordinatePeel.index_lt_pow4_iff_i_lt
#print axioms PEqualNP.InterfaceAudit.CoordinatePeel.peelBits_hub
#print axioms PEqualNP.InterfaceAudit.CoordinatePeel.cpt_peelCode
#print axioms PEqualNP.InterfaceAudit.CoordinatePeel.cpt_queryCode

