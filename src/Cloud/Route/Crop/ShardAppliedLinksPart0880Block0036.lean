import Cloud.Route.Crop.AppliedLinksPart0880Block0036
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0880Block0036
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((880,20859,0,0),P880L20859S0O0.box),((880,20859,1,0),P880L20859S1O0.box),((880,20859,2,0),P880L20859S2O0.box),((880,20895,0,0),P880L20895S0O0.box),((880,20895,1,0),P880L20895S1O0.box),((880,20895,2,0),P880L20895S2O0.box),((880,20895,3,0),P880L20895S3O0.box),((880,20897,0,0),P880L20897S0O0.box),((880,20897,1,0),P880L20897S1O0.box),((880,20897,2,0),P880L20897S2O0.box),((880,20970,0,0),P880L20970S0O0.box),((880,20970,1,0),P880L20970S1O0.box),((880,20970,2,0),P880L20970S2O0.box),((880,20970,3,0),P880L20970S3O0.box),((880,20970,4,0),P880L20970S4O0.box),((880,20970,5,0),P880L20970S5O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP880L20859S0O0 : source (880,20859,0,0) = some P880L20859S0O0.box := by decide +kernel
theorem sourceP880L20859S1O0 : source (880,20859,1,0) = some P880L20859S1O0.box := by decide +kernel
theorem sourceP880L20859S2O0 : source (880,20859,2,0) = some P880L20859S2O0.box := by decide +kernel
theorem sourceP880L20895S0O0 : source (880,20895,0,0) = some P880L20895S0O0.box := by decide +kernel
theorem sourceP880L20895S1O0 : source (880,20895,1,0) = some P880L20895S1O0.box := by decide +kernel
theorem sourceP880L20895S2O0 : source (880,20895,2,0) = some P880L20895S2O0.box := by decide +kernel
theorem sourceP880L20895S3O0 : source (880,20895,3,0) = some P880L20895S3O0.box := by decide +kernel
theorem sourceP880L20897S0O0 : source (880,20897,0,0) = some P880L20897S0O0.box := by decide +kernel
theorem sourceP880L20897S1O0 : source (880,20897,1,0) = some P880L20897S1O0.box := by decide +kernel
theorem sourceP880L20897S2O0 : source (880,20897,2,0) = some P880L20897S2O0.box := by decide +kernel
theorem sourceP880L20970S0O0 : source (880,20970,0,0) = some P880L20970S0O0.box := by decide +kernel
theorem sourceP880L20970S1O0 : source (880,20970,1,0) = some P880L20970S1O0.box := by decide +kernel
theorem sourceP880L20970S2O0 : source (880,20970,2,0) = some P880L20970S2O0.box := by decide +kernel
theorem sourceP880L20970S3O0 : source (880,20970,3,0) = some P880L20970S3O0.box := by decide +kernel
theorem sourceP880L20970S4O0 : source (880,20970,4,0) = some P880L20970S4O0.box := by decide +kernel
theorem sourceP880L20970S5O0 : source (880,20970,5,0) = some P880L20970S5O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (880,20859,0,0) ∨ k = (880,20859,1,0) ∨ k = (880,20859,2,0) ∨ k = (880,20895,0,0) ∨ k = (880,20895,1,0) ∨ k = (880,20895,2,0) ∨ k = (880,20895,3,0) ∨ k = (880,20897,0,0) ∨ k = (880,20897,1,0) ∨ k = (880,20897,2,0) ∨ k = (880,20970,0,0) ∨ k = (880,20970,1,0) ∨ k = (880,20970,2,0) ∨ k = (880,20970,3,0) ∨ k = (880,20970,4,0) ∨ k = (880,20970,5,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0880.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P880L20859S0O0.box = b := Option.some.inj (sourceP880L20859S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0036.rowP880L20859S0O0 p w inside
  · subst k
    have same : P880L20859S1O0.box = b := Option.some.inj (sourceP880L20859S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0036.rowP880L20859S1O0 p w inside
  · subst k
    have same : P880L20859S2O0.box = b := Option.some.inj (sourceP880L20859S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0036.rowP880L20859S2O0 p w inside
  · subst k
    have same : P880L20895S0O0.box = b := Option.some.inj (sourceP880L20895S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0036.rowP880L20895S0O0 p w inside
  · subst k
    have same : P880L20895S1O0.box = b := Option.some.inj (sourceP880L20895S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0036.rowP880L20895S1O0 p w inside
  · subst k
    have same : P880L20895S2O0.box = b := Option.some.inj (sourceP880L20895S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0036.rowP880L20895S2O0 p w inside
  · subst k
    have same : P880L20895S3O0.box = b := Option.some.inj (sourceP880L20895S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0036.rowP880L20895S3O0 p w inside
  · subst k
    have same : P880L20897S0O0.box = b := Option.some.inj (sourceP880L20897S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0036.rowP880L20897S0O0 p w inside
  · subst k
    have same : P880L20897S1O0.box = b := Option.some.inj (sourceP880L20897S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0036.rowP880L20897S1O0 p w inside
  · subst k
    have same : P880L20897S2O0.box = b := Option.some.inj (sourceP880L20897S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0036.rowP880L20897S2O0 p w inside
  · subst k
    have same : P880L20970S0O0.box = b := Option.some.inj (sourceP880L20970S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0036.rowP880L20970S0O0 p w inside
  · subst k
    have same : P880L20970S1O0.box = b := Option.some.inj (sourceP880L20970S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0036.rowP880L20970S1O0 p w inside
  · subst k
    have same : P880L20970S2O0.box = b := Option.some.inj (sourceP880L20970S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0036.rowP880L20970S2O0 p w inside
  · subst k
    have same : P880L20970S3O0.box = b := Option.some.inj (sourceP880L20970S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0036.rowP880L20970S3O0 p w inside
  · subst k
    have same : P880L20970S4O0.box = b := Option.some.inj (sourceP880L20970S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0036.rowP880L20970S4O0 p w inside
  · subst k
    have same : P880L20970S5O0.box = b := Option.some.inj (sourceP880L20970S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0036.rowP880L20970S5O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0880Block0036
