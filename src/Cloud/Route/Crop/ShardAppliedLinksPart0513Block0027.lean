import Cloud.Route.Crop.AppliedLinksPart0513Block0027
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0513Block0027
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((513,6905,16,0),P513L6905S16O0.box),((513,6906,3,0),P513L6906S3O0.box),((513,6906,4,0),P513L6906S4O0.box),((513,6906,5,0),P513L6906S5O0.box),((513,6907,2,0),P513L6907S2O0.box),((513,6907,3,0),P513L6907S3O0.box),((513,6907,10,0),P513L6907S10O0.box),((513,6907,11,0),P513L6907S11O0.box),((513,6915,2,0),P513L6915S2O0.box),((513,6915,3,0),P513L6915S3O0.box),((513,6916,2,0),P513L6916S2O0.box),((513,6916,3,0),P513L6916S3O0.box),((513,6922,1,0),P513L6922S1O0.box),((513,6923,8,0),P513L6923S8O0.box),((513,6944,1,0),P513L6944S1O0.box),((513,6944,2,0),P513L6944S2O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP513L6905S16O0 : source (513,6905,16,0) = some P513L6905S16O0.box := by decide +kernel
theorem sourceP513L6906S3O0 : source (513,6906,3,0) = some P513L6906S3O0.box := by decide +kernel
theorem sourceP513L6906S4O0 : source (513,6906,4,0) = some P513L6906S4O0.box := by decide +kernel
theorem sourceP513L6906S5O0 : source (513,6906,5,0) = some P513L6906S5O0.box := by decide +kernel
theorem sourceP513L6907S2O0 : source (513,6907,2,0) = some P513L6907S2O0.box := by decide +kernel
theorem sourceP513L6907S3O0 : source (513,6907,3,0) = some P513L6907S3O0.box := by decide +kernel
theorem sourceP513L6907S10O0 : source (513,6907,10,0) = some P513L6907S10O0.box := by decide +kernel
theorem sourceP513L6907S11O0 : source (513,6907,11,0) = some P513L6907S11O0.box := by decide +kernel
theorem sourceP513L6915S2O0 : source (513,6915,2,0) = some P513L6915S2O0.box := by decide +kernel
theorem sourceP513L6915S3O0 : source (513,6915,3,0) = some P513L6915S3O0.box := by decide +kernel
theorem sourceP513L6916S2O0 : source (513,6916,2,0) = some P513L6916S2O0.box := by decide +kernel
theorem sourceP513L6916S3O0 : source (513,6916,3,0) = some P513L6916S3O0.box := by decide +kernel
theorem sourceP513L6922S1O0 : source (513,6922,1,0) = some P513L6922S1O0.box := by decide +kernel
theorem sourceP513L6923S8O0 : source (513,6923,8,0) = some P513L6923S8O0.box := by decide +kernel
theorem sourceP513L6944S1O0 : source (513,6944,1,0) = some P513L6944S1O0.box := by decide +kernel
theorem sourceP513L6944S2O0 : source (513,6944,2,0) = some P513L6944S2O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (513,6905,16,0) ∨ k = (513,6906,3,0) ∨ k = (513,6906,4,0) ∨ k = (513,6906,5,0) ∨ k = (513,6907,2,0) ∨ k = (513,6907,3,0) ∨ k = (513,6907,10,0) ∨ k = (513,6907,11,0) ∨ k = (513,6915,2,0) ∨ k = (513,6915,3,0) ∨ k = (513,6916,2,0) ∨ k = (513,6916,3,0) ∨ k = (513,6922,1,0) ∨ k = (513,6923,8,0) ∨ k = (513,6944,1,0) ∨ k = (513,6944,2,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0513.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P513L6905S16O0.box = b := Option.some.inj (sourceP513L6905S16O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0027.rowP513L6905S16O0 p w inside
  · subst k
    have same : P513L6906S3O0.box = b := Option.some.inj (sourceP513L6906S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0027.rowP513L6906S3O0 p w inside
  · subst k
    have same : P513L6906S4O0.box = b := Option.some.inj (sourceP513L6906S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0027.rowP513L6906S4O0 p w inside
  · subst k
    have same : P513L6906S5O0.box = b := Option.some.inj (sourceP513L6906S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0027.rowP513L6906S5O0 p w inside
  · subst k
    have same : P513L6907S2O0.box = b := Option.some.inj (sourceP513L6907S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0027.rowP513L6907S2O0 p w inside
  · subst k
    have same : P513L6907S3O0.box = b := Option.some.inj (sourceP513L6907S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0027.rowP513L6907S3O0 p w inside
  · subst k
    have same : P513L6907S10O0.box = b := Option.some.inj (sourceP513L6907S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0027.rowP513L6907S10O0 p w inside
  · subst k
    have same : P513L6907S11O0.box = b := Option.some.inj (sourceP513L6907S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0027.rowP513L6907S11O0 p w inside
  · subst k
    have same : P513L6915S2O0.box = b := Option.some.inj (sourceP513L6915S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0027.rowP513L6915S2O0 p w inside
  · subst k
    have same : P513L6915S3O0.box = b := Option.some.inj (sourceP513L6915S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0027.rowP513L6915S3O0 p w inside
  · subst k
    have same : P513L6916S2O0.box = b := Option.some.inj (sourceP513L6916S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0027.rowP513L6916S2O0 p w inside
  · subst k
    have same : P513L6916S3O0.box = b := Option.some.inj (sourceP513L6916S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0027.rowP513L6916S3O0 p w inside
  · subst k
    have same : P513L6922S1O0.box = b := Option.some.inj (sourceP513L6922S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0027.rowP513L6922S1O0 p w inside
  · subst k
    have same : P513L6923S8O0.box = b := Option.some.inj (sourceP513L6923S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0027.rowP513L6923S8O0 p w inside
  · subst k
    have same : P513L6944S1O0.box = b := Option.some.inj (sourceP513L6944S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0027.rowP513L6944S1O0 p w inside
  · subst k
    have same : P513L6944S2O0.box = b := Option.some.inj (sourceP513L6944S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0027.rowP513L6944S2O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0513Block0027
