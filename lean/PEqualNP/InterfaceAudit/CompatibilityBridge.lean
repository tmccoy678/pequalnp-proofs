import PEqualNP.InterfaceAudit.CompatibilityScan
import PEqualNP.InterfaceAudit.RedSemantics

/-!
# Compatibility scan bridge

The one shared scanner has two public readings. Identifying its endpoints gives
`vldFin`; leaving them distinct gives `crossFin`. These theorems change no
machine body—they name the relation already returned by the certified scan.
-/

namespace PEqualNP.InterfaceAudit.CompatibilityBridge

open PEqualNP.Library.Universal
open PEqualNP.InterfaceAudit.BinaryDivision
open PEqualNP.InterfaceAudit.CompatibilityScan

theorem compatibilityScan_eq_crossFin (x : List Bool) (k L n i a j b : ℕ) :
    compatibilityScan x n L i a j b =
      decide (Red.crossFin (x, k) L n i a j b) := by
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq, compatibilityScan_eq_true_iff,
    Red.crossFin_iff_cross]
  rfl

theorem compatibilityScan_eq_vldFin (x : List Bool) (k L i a : ℕ) :
    compatibilityScan x (Nat.sqrt x.length) L i a i a =
      decide (Red.vldFin (x, k) L i a) := by
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq, compatibilityScan_eq_true_iff,
    Red.vldFin_iff_vld]
  rfl

theorem scanFlag_crossFin (x n L i a j b : List Bool) (k : ℕ)
    (hn : n.length = Nat.sqrt x.length) :
    scanFlagBase (encodeBase x n L i a j b) =
      bflag (decide (Red.crossFin (x, k) L.length n.length
        (value i) (value a) (value j) (value b))) := by
  rw [scanFlagBase_encode x n L i a j b hn,
    compatibilityScan_eq_crossFin x k]

theorem scanFlag_vldFin (x n L i a : List Bool) (k : ℕ)
    (hn : n.length = Nat.sqrt x.length) :
    scanFlagBase (encodeBase x n L i a i a) =
      bflag (decide (Red.vldFin (x, k) L.length (value i) (value a))) := by
  rw [scanFlagBase_encode x n L i a i a hn, hn,
    compatibilityScan_eq_vldFin x k]

end PEqualNP.InterfaceAudit.CompatibilityBridge

#print axioms PEqualNP.InterfaceAudit.CompatibilityBridge.compatibilityScan_eq_crossFin
#print axioms PEqualNP.InterfaceAudit.CompatibilityBridge.compatibilityScan_eq_vldFin
#print axioms PEqualNP.InterfaceAudit.CompatibilityBridge.scanFlag_crossFin
#print axioms PEqualNP.InterfaceAudit.CompatibilityBridge.scanFlag_vldFin

