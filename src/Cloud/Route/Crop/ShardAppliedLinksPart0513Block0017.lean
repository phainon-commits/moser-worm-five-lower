import Cloud.Route.Crop.AppliedLinksPart0513Block0017
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0513Block0017
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((513,5649,0,0),P513L5649S0O0.box),((513,5649,1,0),P513L5649S1O0.box),((513,5649,2,0),P513L5649S2O0.box),((513,5649,3,0),P513L5649S3O0.box),((513,5649,4,0),P513L5649S4O0.box),((513,5672,0,0),P513L5672S0O0.box),((513,5672,1,0),P513L5672S1O0.box),((513,5769,2,0),P513L5769S2O0.box),((513,5769,3,0),P513L5769S3O0.box),((513,5772,0,0),P513L5772S0O0.box),((513,5772,1,0),P513L5772S1O0.box),((513,5772,3,0),P513L5772S3O0.box),((513,5778,2,0),P513L5778S2O0.box),((513,5790,0,0),P513L5790S0O0.box),((513,5936,0,0),P513L5936S0O0.box),((513,5936,1,0),P513L5936S1O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP513L5649S0O0 : source (513,5649,0,0) = some P513L5649S0O0.box := by decide +kernel
theorem sourceP513L5649S1O0 : source (513,5649,1,0) = some P513L5649S1O0.box := by decide +kernel
theorem sourceP513L5649S2O0 : source (513,5649,2,0) = some P513L5649S2O0.box := by decide +kernel
theorem sourceP513L5649S3O0 : source (513,5649,3,0) = some P513L5649S3O0.box := by decide +kernel
theorem sourceP513L5649S4O0 : source (513,5649,4,0) = some P513L5649S4O0.box := by decide +kernel
theorem sourceP513L5672S0O0 : source (513,5672,0,0) = some P513L5672S0O0.box := by decide +kernel
theorem sourceP513L5672S1O0 : source (513,5672,1,0) = some P513L5672S1O0.box := by decide +kernel
theorem sourceP513L5769S2O0 : source (513,5769,2,0) = some P513L5769S2O0.box := by decide +kernel
theorem sourceP513L5769S3O0 : source (513,5769,3,0) = some P513L5769S3O0.box := by decide +kernel
theorem sourceP513L5772S0O0 : source (513,5772,0,0) = some P513L5772S0O0.box := by decide +kernel
theorem sourceP513L5772S1O0 : source (513,5772,1,0) = some P513L5772S1O0.box := by decide +kernel
theorem sourceP513L5772S3O0 : source (513,5772,3,0) = some P513L5772S3O0.box := by decide +kernel
theorem sourceP513L5778S2O0 : source (513,5778,2,0) = some P513L5778S2O0.box := by decide +kernel
theorem sourceP513L5790S0O0 : source (513,5790,0,0) = some P513L5790S0O0.box := by decide +kernel
theorem sourceP513L5936S0O0 : source (513,5936,0,0) = some P513L5936S0O0.box := by decide +kernel
theorem sourceP513L5936S1O0 : source (513,5936,1,0) = some P513L5936S1O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (513,5649,0,0) ∨ k = (513,5649,1,0) ∨ k = (513,5649,2,0) ∨ k = (513,5649,3,0) ∨ k = (513,5649,4,0) ∨ k = (513,5672,0,0) ∨ k = (513,5672,1,0) ∨ k = (513,5769,2,0) ∨ k = (513,5769,3,0) ∨ k = (513,5772,0,0) ∨ k = (513,5772,1,0) ∨ k = (513,5772,3,0) ∨ k = (513,5778,2,0) ∨ k = (513,5790,0,0) ∨ k = (513,5936,0,0) ∨ k = (513,5936,1,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0513.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P513L5649S0O0.box = b := Option.some.inj (sourceP513L5649S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0017.rowP513L5649S0O0 p w inside
  · subst k
    have same : P513L5649S1O0.box = b := Option.some.inj (sourceP513L5649S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0017.rowP513L5649S1O0 p w inside
  · subst k
    have same : P513L5649S2O0.box = b := Option.some.inj (sourceP513L5649S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0017.rowP513L5649S2O0 p w inside
  · subst k
    have same : P513L5649S3O0.box = b := Option.some.inj (sourceP513L5649S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0017.rowP513L5649S3O0 p w inside
  · subst k
    have same : P513L5649S4O0.box = b := Option.some.inj (sourceP513L5649S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0017.rowP513L5649S4O0 p w inside
  · subst k
    have same : P513L5672S0O0.box = b := Option.some.inj (sourceP513L5672S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0017.rowP513L5672S0O0 p w inside
  · subst k
    have same : P513L5672S1O0.box = b := Option.some.inj (sourceP513L5672S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0017.rowP513L5672S1O0 p w inside
  · subst k
    have same : P513L5769S2O0.box = b := Option.some.inj (sourceP513L5769S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0017.rowP513L5769S2O0 p w inside
  · subst k
    have same : P513L5769S3O0.box = b := Option.some.inj (sourceP513L5769S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0017.rowP513L5769S3O0 p w inside
  · subst k
    have same : P513L5772S0O0.box = b := Option.some.inj (sourceP513L5772S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0017.rowP513L5772S0O0 p w inside
  · subst k
    have same : P513L5772S1O0.box = b := Option.some.inj (sourceP513L5772S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0017.rowP513L5772S1O0 p w inside
  · subst k
    have same : P513L5772S3O0.box = b := Option.some.inj (sourceP513L5772S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0017.rowP513L5772S3O0 p w inside
  · subst k
    have same : P513L5778S2O0.box = b := Option.some.inj (sourceP513L5778S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0017.rowP513L5778S2O0 p w inside
  · subst k
    have same : P513L5790S0O0.box = b := Option.some.inj (sourceP513L5790S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0017.rowP513L5790S0O0 p w inside
  · subst k
    have same : P513L5936S0O0.box = b := Option.some.inj (sourceP513L5936S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0017.rowP513L5936S0O0 p w inside
  · subst k
    have same : P513L5936S1O0.box = b := Option.some.inj (sourceP513L5936S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0017.rowP513L5936S1O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0513Block0017
