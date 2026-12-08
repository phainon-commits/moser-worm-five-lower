import Cloud.Route.Crop.AppliedLinksPart0513Block0018
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0513Block0018
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((513,5936,2,0),P513L5936S2O0.box),((513,5936,3,0),P513L5936S3O0.box),((513,5936,4,0),P513L5936S4O0.box),((513,5940,0,0),P513L5940S0O0.box),((513,5940,1,0),P513L5940S1O0.box),((513,5940,2,0),P513L5940S2O0.box),((513,5940,3,0),P513L5940S3O0.box),((513,5975,1,0),P513L5975S1O0.box),((513,6375,0,0),P513L6375S0O0.box),((513,6375,4,0),P513L6375S4O0.box),((513,6375,5,0),P513L6375S5O0.box),((513,6382,0,0),P513L6382S0O0.box),((513,6382,1,0),P513L6382S1O0.box),((513,6382,2,0),P513L6382S2O0.box),((513,6382,3,0),P513L6382S3O0.box),((513,6474,0,0),P513L6474S0O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP513L5936S2O0 : source (513,5936,2,0) = some P513L5936S2O0.box := by decide +kernel
theorem sourceP513L5936S3O0 : source (513,5936,3,0) = some P513L5936S3O0.box := by decide +kernel
theorem sourceP513L5936S4O0 : source (513,5936,4,0) = some P513L5936S4O0.box := by decide +kernel
theorem sourceP513L5940S0O0 : source (513,5940,0,0) = some P513L5940S0O0.box := by decide +kernel
theorem sourceP513L5940S1O0 : source (513,5940,1,0) = some P513L5940S1O0.box := by decide +kernel
theorem sourceP513L5940S2O0 : source (513,5940,2,0) = some P513L5940S2O0.box := by decide +kernel
theorem sourceP513L5940S3O0 : source (513,5940,3,0) = some P513L5940S3O0.box := by decide +kernel
theorem sourceP513L5975S1O0 : source (513,5975,1,0) = some P513L5975S1O0.box := by decide +kernel
theorem sourceP513L6375S0O0 : source (513,6375,0,0) = some P513L6375S0O0.box := by decide +kernel
theorem sourceP513L6375S4O0 : source (513,6375,4,0) = some P513L6375S4O0.box := by decide +kernel
theorem sourceP513L6375S5O0 : source (513,6375,5,0) = some P513L6375S5O0.box := by decide +kernel
theorem sourceP513L6382S0O0 : source (513,6382,0,0) = some P513L6382S0O0.box := by decide +kernel
theorem sourceP513L6382S1O0 : source (513,6382,1,0) = some P513L6382S1O0.box := by decide +kernel
theorem sourceP513L6382S2O0 : source (513,6382,2,0) = some P513L6382S2O0.box := by decide +kernel
theorem sourceP513L6382S3O0 : source (513,6382,3,0) = some P513L6382S3O0.box := by decide +kernel
theorem sourceP513L6474S0O0 : source (513,6474,0,0) = some P513L6474S0O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (513,5936,2,0) ∨ k = (513,5936,3,0) ∨ k = (513,5936,4,0) ∨ k = (513,5940,0,0) ∨ k = (513,5940,1,0) ∨ k = (513,5940,2,0) ∨ k = (513,5940,3,0) ∨ k = (513,5975,1,0) ∨ k = (513,6375,0,0) ∨ k = (513,6375,4,0) ∨ k = (513,6375,5,0) ∨ k = (513,6382,0,0) ∨ k = (513,6382,1,0) ∨ k = (513,6382,2,0) ∨ k = (513,6382,3,0) ∨ k = (513,6474,0,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0513.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P513L5936S2O0.box = b := Option.some.inj (sourceP513L5936S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0018.rowP513L5936S2O0 p w inside
  · subst k
    have same : P513L5936S3O0.box = b := Option.some.inj (sourceP513L5936S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0018.rowP513L5936S3O0 p w inside
  · subst k
    have same : P513L5936S4O0.box = b := Option.some.inj (sourceP513L5936S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0018.rowP513L5936S4O0 p w inside
  · subst k
    have same : P513L5940S0O0.box = b := Option.some.inj (sourceP513L5940S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0018.rowP513L5940S0O0 p w inside
  · subst k
    have same : P513L5940S1O0.box = b := Option.some.inj (sourceP513L5940S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0018.rowP513L5940S1O0 p w inside
  · subst k
    have same : P513L5940S2O0.box = b := Option.some.inj (sourceP513L5940S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0018.rowP513L5940S2O0 p w inside
  · subst k
    have same : P513L5940S3O0.box = b := Option.some.inj (sourceP513L5940S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0018.rowP513L5940S3O0 p w inside
  · subst k
    have same : P513L5975S1O0.box = b := Option.some.inj (sourceP513L5975S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0018.rowP513L5975S1O0 p w inside
  · subst k
    have same : P513L6375S0O0.box = b := Option.some.inj (sourceP513L6375S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0018.rowP513L6375S0O0 p w inside
  · subst k
    have same : P513L6375S4O0.box = b := Option.some.inj (sourceP513L6375S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0018.rowP513L6375S4O0 p w inside
  · subst k
    have same : P513L6375S5O0.box = b := Option.some.inj (sourceP513L6375S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0018.rowP513L6375S5O0 p w inside
  · subst k
    have same : P513L6382S0O0.box = b := Option.some.inj (sourceP513L6382S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0018.rowP513L6382S0O0 p w inside
  · subst k
    have same : P513L6382S1O0.box = b := Option.some.inj (sourceP513L6382S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0018.rowP513L6382S1O0 p w inside
  · subst k
    have same : P513L6382S2O0.box = b := Option.some.inj (sourceP513L6382S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0018.rowP513L6382S2O0 p w inside
  · subst k
    have same : P513L6382S3O0.box = b := Option.some.inj (sourceP513L6382S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0018.rowP513L6382S3O0 p w inside
  · subst k
    have same : P513L6474S0O0.box = b := Option.some.inj (sourceP513L6474S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0018.rowP513L6474S0O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0513Block0018
