import PEqualNP.InterfaceAudit.ExplicitTabulator
import PEqualNP.InterfaceAudit.WithinComposition

/-!
# Complete explicit reduction materializer

The public instance is parsed once. The binary parameter is carried beside the
source while a second copy grows into the exact `k ^ 4` output clock. The
clocked indexed machine then returns the public parameter header followed by
the explicit reduction data.

The work theorem is object-dependent: clock construction is charged only to
the parameter copy, while the untouched source is charged linearly by the
first-component carrier.
-/

namespace PEqualNP.InterfaceAudit.ExplicitMaterializer

open PEqualNP.Library PEqualNP.Library.Machines PEqualNP.Library.Universal
open PEqualNP.CircuitLowerBounds
open PEqualNP.InterfaceAudit
open PEqualNP.InterfaceAudit.EncodeNatParser
open PEqualNP.InterfaceAudit.ParameterClock
open PEqualNP.InterfaceAudit.ExplicitTabulator

local notation "CPTs" =>
  ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x)

def pairEncoding (p : List Bool × List Bool) : List (Bool ⊕ Bool) :=
  PEqualNP.Library.Machines.Gen.gpair p

theorem pairEncoding_eq_encodePair :
    pairEncoding = PEqualNP.Library.encodePair := by
  funext p
  rfl

/-- Parse the public parameter and keep one copy beside the source while the
other copy is exposed to the clock machine. -/
def seed (w : List Bool) : List Bool × List Bool :=
  (readBits w, pairB (readBits w) (dropNat w))

def clockPair (p : List Bool × List Bool) : List Bool × List Bool :=
  (outputClock p.1, p.2)

def emitPair (p : List Bool × List Bool) : List Bool :=
  tabulateEncoded (pairB p.1 p.2)

def materialize (w : List Bool) : List Bool :=
  emitPair (clockPair (seed w))

theorem cpt_seed :
    ComputableInPolyTime (fun x : List Bool => x) pairEncoding seed := by
  have harg : CPTs (fun w => pairB (readBits w) (dropNat w)) :=
    cpt_pairB2 cpt_readBits cpt_dropNat
  have h := cpt_pair cpt_readBits harg
  rw [pairEncoding_eq_encodePair]
  change ComputableInPolyTime (fun x : List Bool => x)
    PEqualNP.Library.encodePair
    (fun w => (readBits w, pairB (readBits w) (dropNat w)))
  exact h

theorem cpt_emitPair :
    ComputableInPolyTime pairEncoding (fun x : List Bool => x) emitPair := by
  have h := cpt_comp cpt_pairB cpt_tabulateEncoded
  rw [pairEncoding_eq_encodePair]
  change ComputableInPolyTime PEqualNP.Library.encodePair
    (fun x : List Bool => x)
    (fun p => tabulateEncoded (pairB p.1 p.2))
  exact h

theorem seed_encoded (x : List Bool) (k : ℕ) :
    seed (Red.EA (x, k)) = (k.bits, pairB k.bits x) := by
  have h := split_encodeNat k x
  simp [seed, Red.EA, h.1, h.2]

theorem materialize_encoded (x : List Bool) (k : ℕ) :
    materialize (Red.EA (x, k)) = Red.EA (Red.red (x, k)) := by
  rw [materialize, seed_encoded]
  simpa only [clockPair, emitPair, explicitEncoded] using
    (explicitEncoded_eq_red x k)

def clockPairTime (pack finish : Polynomial ℕ)
    (p : List Bool × List Bool) : ℕ :=
  outputTime pack finish p.1.length + 2 * p.1.length + 2 * p.2.length +
    2 * (outputClock p.1).length + 5

def materializeTime (seedPoly tabPoly pack finish : Polynomial ℕ)
    (p : List Bool × ℕ) : ℕ :=
  let s := seed (Red.EA p)
  let c := clockPair s
  (seedPoly.eval (Red.EA p).length + (2 * (pairEncoding s).length + 2) +
      clockPairTime pack finish s) +
    (2 * (pairEncoding c).length + 2) + tabPoly.eval (pairEncoding c).length

/-- One literal TM2 computes the complete public reduction. The exact bound
keeps the parameter clock work separate from the linearly carried source. -/
theorem materialize_within :
    ∃ seedPoly tabPoly pack finish : Polynomial ℕ,
      ComputableWithin Red.EA Red.EA Red.red
        (materializeTime seedPoly tabPoly pack finish) := by
  obtain ⟨seedPoly, hseed⟩ := computableWithinG_of_polyTime cpt_seed
  obtain ⟨pack, finish, hclock⟩ := outputClock_time
  have hclockWithin := computableWithinG_of_time hclock
  have hfirst := computableWithinG_first (C := Bool)
    (fun x : List Bool => x) (fun x : List Bool => x)
    outputClock (fun k => outputTime pack finish k.length) hclockWithin
  obtain ⟨tabPoly, htab⟩ := computableWithinG_of_polyTime cpt_emitPair
  have hseedClock := computableWithinG_comp
    (fun x : List Bool => x) pairEncoding pairEncoding
    seed clockPair
    (fun w => seedPoly.eval w.length)
    (clockPairTime pack finish) hseed hfirst
  have hraw := computableWithinG_comp
    (fun x : List Bool => x) pairEncoding (fun x : List Bool => x)
    (fun w => clockPair (seed w)) emitPair
    (fun w => seedPoly.eval w.length + (2 * (pairEncoding (seed w)).length + 2) +
      clockPairTime pack finish (seed w))
    (fun p => tabPoly.eval (pairEncoding p).length) hseedClock htab
  have hreindexed := computableWithinG_reindex hraw Red.EA
  have hred : ComputableWithinG Red.EA Red.EA Red.red
      (materializeTime seedPoly tabPoly pack finish) := by
    apply computableWithinG_congr hreindexed
    intro p
    exact materialize_encoded p.1 p.2
  refine ⟨seedPoly, tabPoly, pack, finish, ?_⟩
  exact hred

end PEqualNP.InterfaceAudit.ExplicitMaterializer

#print axioms PEqualNP.InterfaceAudit.ExplicitMaterializer.seed_encoded
#print axioms PEqualNP.InterfaceAudit.ExplicitMaterializer.materialize_encoded
#print axioms PEqualNP.InterfaceAudit.ExplicitMaterializer.materialize_within

