import Cloud.Route.Crop.AppliedLinksPart0513Block0020
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0513Block0020
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((513,6591,3,0),P513L6591S3O0.box),((513,6610,1,0),P513L6610S1O0.box),((513,6611,1,0),P513L6611S1O0.box),((513,6616,2,0),P513L6616S2O0.box),((513,6616,5,0),P513L6616S5O0.box),((513,6619,0,0),P513L6619S0O0.box),((513,6621,1,0),P513L6621S1O0.box),((513,6621,5,0),P513L6621S5O0.box),((513,6630,2,0),P513L6630S2O0.box),((513,6630,5,0),P513L6630S5O0.box),((513,6631,5,0),P513L6631S5O0.box),((513,6640,4,0),P513L6640S4O0.box),((513,6649,2,0),P513L6649S2O0.box),((513,6653,0,0),P513L6653S0O0.box),((513,6660,1,0),P513L6660S1O0.box),((513,6660,3,0),P513L6660S3O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP513L6591S3O0 : source (513,6591,3,0) = some P513L6591S3O0.box := by decide +kernel
theorem sourceP513L6610S1O0 : source (513,6610,1,0) = some P513L6610S1O0.box := by decide +kernel
theorem sourceP513L6611S1O0 : source (513,6611,1,0) = some P513L6611S1O0.box := by decide +kernel
theorem sourceP513L6616S2O0 : source (513,6616,2,0) = some P513L6616S2O0.box := by decide +kernel
theorem sourceP513L6616S5O0 : source (513,6616,5,0) = some P513L6616S5O0.box := by decide +kernel
theorem sourceP513L6619S0O0 : source (513,6619,0,0) = some P513L6619S0O0.box := by decide +kernel
theorem sourceP513L6621S1O0 : source (513,6621,1,0) = some P513L6621S1O0.box := by decide +kernel
theorem sourceP513L6621S5O0 : source (513,6621,5,0) = some P513L6621S5O0.box := by decide +kernel
theorem sourceP513L6630S2O0 : source (513,6630,2,0) = some P513L6630S2O0.box := by decide +kernel
theorem sourceP513L6630S5O0 : source (513,6630,5,0) = some P513L6630S5O0.box := by decide +kernel
theorem sourceP513L6631S5O0 : source (513,6631,5,0) = some P513L6631S5O0.box := by decide +kernel
theorem sourceP513L6640S4O0 : source (513,6640,4,0) = some P513L6640S4O0.box := by decide +kernel
theorem sourceP513L6649S2O0 : source (513,6649,2,0) = some P513L6649S2O0.box := by decide +kernel
theorem sourceP513L6653S0O0 : source (513,6653,0,0) = some P513L6653S0O0.box := by decide +kernel
theorem sourceP513L6660S1O0 : source (513,6660,1,0) = some P513L6660S1O0.box := by decide +kernel
theorem sourceP513L6660S3O0 : source (513,6660,3,0) = some P513L6660S3O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (513,6591,3,0) ∨ k = (513,6610,1,0) ∨ k = (513,6611,1,0) ∨ k = (513,6616,2,0) ∨ k = (513,6616,5,0) ∨ k = (513,6619,0,0) ∨ k = (513,6621,1,0) ∨ k = (513,6621,5,0) ∨ k = (513,6630,2,0) ∨ k = (513,6630,5,0) ∨ k = (513,6631,5,0) ∨ k = (513,6640,4,0) ∨ k = (513,6649,2,0) ∨ k = (513,6653,0,0) ∨ k = (513,6660,1,0) ∨ k = (513,6660,3,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0513.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P513L6591S3O0.box = b := Option.some.inj (sourceP513L6591S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0020.rowP513L6591S3O0 p w inside
  · subst k
    have same : P513L6610S1O0.box = b := Option.some.inj (sourceP513L6610S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0020.rowP513L6610S1O0 p w inside
  · subst k
    have same : P513L6611S1O0.box = b := Option.some.inj (sourceP513L6611S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0020.rowP513L6611S1O0 p w inside
  · subst k
    have same : P513L6616S2O0.box = b := Option.some.inj (sourceP513L6616S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0020.rowP513L6616S2O0 p w inside
  · subst k
    have same : P513L6616S5O0.box = b := Option.some.inj (sourceP513L6616S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0020.rowP513L6616S5O0 p w inside
  · subst k
    have same : P513L6619S0O0.box = b := Option.some.inj (sourceP513L6619S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0020.rowP513L6619S0O0 p w inside
  · subst k
    have same : P513L6621S1O0.box = b := Option.some.inj (sourceP513L6621S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0020.rowP513L6621S1O0 p w inside
  · subst k
    have same : P513L6621S5O0.box = b := Option.some.inj (sourceP513L6621S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0020.rowP513L6621S5O0 p w inside
  · subst k
    have same : P513L6630S2O0.box = b := Option.some.inj (sourceP513L6630S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0020.rowP513L6630S2O0 p w inside
  · subst k
    have same : P513L6630S5O0.box = b := Option.some.inj (sourceP513L6630S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0020.rowP513L6630S5O0 p w inside
  · subst k
    have same : P513L6631S5O0.box = b := Option.some.inj (sourceP513L6631S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0020.rowP513L6631S5O0 p w inside
  · subst k
    have same : P513L6640S4O0.box = b := Option.some.inj (sourceP513L6640S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0020.rowP513L6640S4O0 p w inside
  · subst k
    have same : P513L6649S2O0.box = b := Option.some.inj (sourceP513L6649S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0020.rowP513L6649S2O0 p w inside
  · subst k
    have same : P513L6653S0O0.box = b := Option.some.inj (sourceP513L6653S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0020.rowP513L6653S0O0 p w inside
  · subst k
    have same : P513L6660S1O0.box = b := Option.some.inj (sourceP513L6660S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0020.rowP513L6660S1O0 p w inside
  · subst k
    have same : P513L6660S3O0.box = b := Option.some.inj (sourceP513L6660S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0020.rowP513L6660S3O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0513Block0020
