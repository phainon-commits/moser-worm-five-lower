import Cloud.Route.Crop.AppliedLinksPart0880Block0008
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0880Block0008
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((880,11232,12,0),P880L11232S12O0.box),((880,11232,14,0),P880L11232S14O0.box),((880,11248,0,0),P880L11248S0O0.box),((880,11248,1,0),P880L11248S1O0.box),((880,11438,3,0),P880L11438S3O0.box),((880,11438,4,0),P880L11438S4O0.box),((880,11463,0,0),P880L11463S0O0.box),((880,11463,1,0),P880L11463S1O0.box),((880,11463,2,0),P880L11463S2O0.box),((880,11478,1,0),P880L11478S1O0.box),((880,11478,2,0),P880L11478S2O0.box),((880,11478,3,0),P880L11478S3O0.box),((880,11483,1,0),P880L11483S1O0.box),((880,11507,2,0),P880L11507S2O0.box),((880,11508,2,0),P880L11508S2O0.box),((880,11508,5,0),P880L11508S5O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP880L11232S12O0 : source (880,11232,12,0) = some P880L11232S12O0.box := by decide +kernel
theorem sourceP880L11232S14O0 : source (880,11232,14,0) = some P880L11232S14O0.box := by decide +kernel
theorem sourceP880L11248S0O0 : source (880,11248,0,0) = some P880L11248S0O0.box := by decide +kernel
theorem sourceP880L11248S1O0 : source (880,11248,1,0) = some P880L11248S1O0.box := by decide +kernel
theorem sourceP880L11438S3O0 : source (880,11438,3,0) = some P880L11438S3O0.box := by decide +kernel
theorem sourceP880L11438S4O0 : source (880,11438,4,0) = some P880L11438S4O0.box := by decide +kernel
theorem sourceP880L11463S0O0 : source (880,11463,0,0) = some P880L11463S0O0.box := by decide +kernel
theorem sourceP880L11463S1O0 : source (880,11463,1,0) = some P880L11463S1O0.box := by decide +kernel
theorem sourceP880L11463S2O0 : source (880,11463,2,0) = some P880L11463S2O0.box := by decide +kernel
theorem sourceP880L11478S1O0 : source (880,11478,1,0) = some P880L11478S1O0.box := by decide +kernel
theorem sourceP880L11478S2O0 : source (880,11478,2,0) = some P880L11478S2O0.box := by decide +kernel
theorem sourceP880L11478S3O0 : source (880,11478,3,0) = some P880L11478S3O0.box := by decide +kernel
theorem sourceP880L11483S1O0 : source (880,11483,1,0) = some P880L11483S1O0.box := by decide +kernel
theorem sourceP880L11507S2O0 : source (880,11507,2,0) = some P880L11507S2O0.box := by decide +kernel
theorem sourceP880L11508S2O0 : source (880,11508,2,0) = some P880L11508S2O0.box := by decide +kernel
theorem sourceP880L11508S5O0 : source (880,11508,5,0) = some P880L11508S5O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (880,11232,12,0) ∨ k = (880,11232,14,0) ∨ k = (880,11248,0,0) ∨ k = (880,11248,1,0) ∨ k = (880,11438,3,0) ∨ k = (880,11438,4,0) ∨ k = (880,11463,0,0) ∨ k = (880,11463,1,0) ∨ k = (880,11463,2,0) ∨ k = (880,11478,1,0) ∨ k = (880,11478,2,0) ∨ k = (880,11478,3,0) ∨ k = (880,11483,1,0) ∨ k = (880,11507,2,0) ∨ k = (880,11508,2,0) ∨ k = (880,11508,5,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0880.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P880L11232S12O0.box = b := Option.some.inj (sourceP880L11232S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0008.rowP880L11232S12O0 p w inside
  · subst k
    have same : P880L11232S14O0.box = b := Option.some.inj (sourceP880L11232S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0008.rowP880L11232S14O0 p w inside
  · subst k
    have same : P880L11248S0O0.box = b := Option.some.inj (sourceP880L11248S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0008.rowP880L11248S0O0 p w inside
  · subst k
    have same : P880L11248S1O0.box = b := Option.some.inj (sourceP880L11248S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0008.rowP880L11248S1O0 p w inside
  · subst k
    have same : P880L11438S3O0.box = b := Option.some.inj (sourceP880L11438S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0008.rowP880L11438S3O0 p w inside
  · subst k
    have same : P880L11438S4O0.box = b := Option.some.inj (sourceP880L11438S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0008.rowP880L11438S4O0 p w inside
  · subst k
    have same : P880L11463S0O0.box = b := Option.some.inj (sourceP880L11463S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0008.rowP880L11463S0O0 p w inside
  · subst k
    have same : P880L11463S1O0.box = b := Option.some.inj (sourceP880L11463S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0008.rowP880L11463S1O0 p w inside
  · subst k
    have same : P880L11463S2O0.box = b := Option.some.inj (sourceP880L11463S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0008.rowP880L11463S2O0 p w inside
  · subst k
    have same : P880L11478S1O0.box = b := Option.some.inj (sourceP880L11478S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0008.rowP880L11478S1O0 p w inside
  · subst k
    have same : P880L11478S2O0.box = b := Option.some.inj (sourceP880L11478S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0008.rowP880L11478S2O0 p w inside
  · subst k
    have same : P880L11478S3O0.box = b := Option.some.inj (sourceP880L11478S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0008.rowP880L11478S3O0 p w inside
  · subst k
    have same : P880L11483S1O0.box = b := Option.some.inj (sourceP880L11483S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0008.rowP880L11483S1O0 p w inside
  · subst k
    have same : P880L11507S2O0.box = b := Option.some.inj (sourceP880L11507S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0008.rowP880L11507S2O0 p w inside
  · subst k
    have same : P880L11508S2O0.box = b := Option.some.inj (sourceP880L11508S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0008.rowP880L11508S2O0 p w inside
  · subst k
    have same : P880L11508S5O0.box = b := Option.some.inj (sourceP880L11508S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0008.rowP880L11508S5O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0880Block0008
