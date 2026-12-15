import PEqualNP.Library.Universal.Strings

/-!
# Compatibility check for the SIM-T2 input-stack encoding

Local inactive audit only.  This file does not alter or claim the public task.
-/

namespace PEqualNP.InterfaceAudit.SIMT2Compatibility

open PEqualNP.Library.Universal

def inlineEnc (s : List ℕ) : List Bool :=
  s.flatMap (fun x => List.replicate (x + 1) true ++ [false])

theorem inlineEnc_eq_encNs (s : List ℕ) : inlineEnc s = encNs s := by
  rfl

theorem inlineEnc_cons (x : ℕ) (s : List ℕ) :
    inlineEnc (x :: s) =
      (List.replicate (x + 1) true ++ [false]) ++ inlineEnc s := by
  rfl

theorem inlineEnc_append (s t : List ℕ) :
    inlineEnc (s ++ t) = inlineEnc s ++ inlineEnc t := by
  simpa [inlineEnc_eq_encNs] using encNs_append s t

end PEqualNP.InterfaceAudit.SIMT2Compatibility

#print axioms PEqualNP.InterfaceAudit.SIMT2Compatibility.inlineEnc_eq_encNs
#print axioms PEqualNP.InterfaceAudit.SIMT2Compatibility.inlineEnc_append

