import Cloud.Route.Crop.AppliedLinksPart0513Block0036
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0513Block0036
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((513,7893,7,0),P513L7893S7O0.box),((513,7893,8,0),P513L7893S8O0.box),((513,7893,16,0),P513L7893S16O0.box),((513,7916,4,0),P513L7916S4O0.box),((513,7936,1,0),P513L7936S1O0.box),((513,7942,0,0),P513L7942S0O0.box),((513,7948,2,0),P513L7948S2O0.box),((513,7948,8,0),P513L7948S8O0.box),((513,7951,1,0),P513L7951S1O0.box),((513,7952,0,0),P513L7952S0O0.box),((513,7952,1,0),P513L7952S1O0.box),((513,7963,1,0),P513L7963S1O0.box),((513,7967,1,0),P513L7967S1O0.box),((513,7967,3,0),P513L7967S3O0.box),((513,7967,10,0),P513L7967S10O0.box),((513,7972,0,0),P513L7972S0O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP513L7893S7O0 : source (513,7893,7,0) = some P513L7893S7O0.box := by decide +kernel
theorem sourceP513L7893S8O0 : source (513,7893,8,0) = some P513L7893S8O0.box := by decide +kernel
theorem sourceP513L7893S16O0 : source (513,7893,16,0) = some P513L7893S16O0.box := by decide +kernel
theorem sourceP513L7916S4O0 : source (513,7916,4,0) = some P513L7916S4O0.box := by decide +kernel
theorem sourceP513L7936S1O0 : source (513,7936,1,0) = some P513L7936S1O0.box := by decide +kernel
theorem sourceP513L7942S0O0 : source (513,7942,0,0) = some P513L7942S0O0.box := by decide +kernel
theorem sourceP513L7948S2O0 : source (513,7948,2,0) = some P513L7948S2O0.box := by decide +kernel
theorem sourceP513L7948S8O0 : source (513,7948,8,0) = some P513L7948S8O0.box := by decide +kernel
theorem sourceP513L7951S1O0 : source (513,7951,1,0) = some P513L7951S1O0.box := by decide +kernel
theorem sourceP513L7952S0O0 : source (513,7952,0,0) = some P513L7952S0O0.box := by decide +kernel
theorem sourceP513L7952S1O0 : source (513,7952,1,0) = some P513L7952S1O0.box := by decide +kernel
theorem sourceP513L7963S1O0 : source (513,7963,1,0) = some P513L7963S1O0.box := by decide +kernel
theorem sourceP513L7967S1O0 : source (513,7967,1,0) = some P513L7967S1O0.box := by decide +kernel
theorem sourceP513L7967S3O0 : source (513,7967,3,0) = some P513L7967S3O0.box := by decide +kernel
theorem sourceP513L7967S10O0 : source (513,7967,10,0) = some P513L7967S10O0.box := by decide +kernel
theorem sourceP513L7972S0O0 : source (513,7972,0,0) = some P513L7972S0O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (513,7893,7,0) ∨ k = (513,7893,8,0) ∨ k = (513,7893,16,0) ∨ k = (513,7916,4,0) ∨ k = (513,7936,1,0) ∨ k = (513,7942,0,0) ∨ k = (513,7948,2,0) ∨ k = (513,7948,8,0) ∨ k = (513,7951,1,0) ∨ k = (513,7952,0,0) ∨ k = (513,7952,1,0) ∨ k = (513,7963,1,0) ∨ k = (513,7967,1,0) ∨ k = (513,7967,3,0) ∨ k = (513,7967,10,0) ∨ k = (513,7972,0,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0513.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P513L7893S7O0.box = b := Option.some.inj (sourceP513L7893S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0036.rowP513L7893S7O0 p w inside
  · subst k
    have same : P513L7893S8O0.box = b := Option.some.inj (sourceP513L7893S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0036.rowP513L7893S8O0 p w inside
  · subst k
    have same : P513L7893S16O0.box = b := Option.some.inj (sourceP513L7893S16O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0036.rowP513L7893S16O0 p w inside
  · subst k
    have same : P513L7916S4O0.box = b := Option.some.inj (sourceP513L7916S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0036.rowP513L7916S4O0 p w inside
  · subst k
    have same : P513L7936S1O0.box = b := Option.some.inj (sourceP513L7936S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0036.rowP513L7936S1O0 p w inside
  · subst k
    have same : P513L7942S0O0.box = b := Option.some.inj (sourceP513L7942S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0036.rowP513L7942S0O0 p w inside
  · subst k
    have same : P513L7948S2O0.box = b := Option.some.inj (sourceP513L7948S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0036.rowP513L7948S2O0 p w inside
  · subst k
    have same : P513L7948S8O0.box = b := Option.some.inj (sourceP513L7948S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0036.rowP513L7948S8O0 p w inside
  · subst k
    have same : P513L7951S1O0.box = b := Option.some.inj (sourceP513L7951S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0036.rowP513L7951S1O0 p w inside
  · subst k
    have same : P513L7952S0O0.box = b := Option.some.inj (sourceP513L7952S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0036.rowP513L7952S0O0 p w inside
  · subst k
    have same : P513L7952S1O0.box = b := Option.some.inj (sourceP513L7952S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0036.rowP513L7952S1O0 p w inside
  · subst k
    have same : P513L7963S1O0.box = b := Option.some.inj (sourceP513L7963S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0036.rowP513L7963S1O0 p w inside
  · subst k
    have same : P513L7967S1O0.box = b := Option.some.inj (sourceP513L7967S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0036.rowP513L7967S1O0 p w inside
  · subst k
    have same : P513L7967S3O0.box = b := Option.some.inj (sourceP513L7967S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0036.rowP513L7967S3O0 p w inside
  · subst k
    have same : P513L7967S10O0.box = b := Option.some.inj (sourceP513L7967S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0036.rowP513L7967S10O0 p w inside
  · subst k
    have same : P513L7972S0O0.box = b := Option.some.inj (sourceP513L7972S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0036.rowP513L7972S0O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0513Block0036
