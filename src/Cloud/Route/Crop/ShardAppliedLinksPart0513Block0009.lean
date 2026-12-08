import Cloud.Route.Crop.AppliedLinksPart0513Block0009
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0513Block0009
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((513,4184,3,0),P513L4184S3O0.box),((513,4187,4,0),P513L4187S4O0.box),((513,4188,3,0),P513L4188S3O0.box),((513,4189,2,0),P513L4189S2O0.box),((513,4189,3,0),P513L4189S3O0.box),((513,4192,2,0),P513L4192S2O0.box),((513,4192,3,0),P513L4192S3O0.box),((513,4197,0,0),P513L4197S0O0.box),((513,4197,3,0),P513L4197S3O0.box),((513,4197,4,0),P513L4197S4O0.box),((513,4197,6,0),P513L4197S6O0.box),((513,4197,11,0),P513L4197S11O0.box),((513,4201,2,0),P513L4201S2O0.box),((513,4207,0,0),P513L4207S0O0.box),((513,4207,2,0),P513L4207S2O0.box),((513,4208,2,0),P513L4208S2O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP513L4184S3O0 : source (513,4184,3,0) = some P513L4184S3O0.box := by decide +kernel
theorem sourceP513L4187S4O0 : source (513,4187,4,0) = some P513L4187S4O0.box := by decide +kernel
theorem sourceP513L4188S3O0 : source (513,4188,3,0) = some P513L4188S3O0.box := by decide +kernel
theorem sourceP513L4189S2O0 : source (513,4189,2,0) = some P513L4189S2O0.box := by decide +kernel
theorem sourceP513L4189S3O0 : source (513,4189,3,0) = some P513L4189S3O0.box := by decide +kernel
theorem sourceP513L4192S2O0 : source (513,4192,2,0) = some P513L4192S2O0.box := by decide +kernel
theorem sourceP513L4192S3O0 : source (513,4192,3,0) = some P513L4192S3O0.box := by decide +kernel
theorem sourceP513L4197S0O0 : source (513,4197,0,0) = some P513L4197S0O0.box := by decide +kernel
theorem sourceP513L4197S3O0 : source (513,4197,3,0) = some P513L4197S3O0.box := by decide +kernel
theorem sourceP513L4197S4O0 : source (513,4197,4,0) = some P513L4197S4O0.box := by decide +kernel
theorem sourceP513L4197S6O0 : source (513,4197,6,0) = some P513L4197S6O0.box := by decide +kernel
theorem sourceP513L4197S11O0 : source (513,4197,11,0) = some P513L4197S11O0.box := by decide +kernel
theorem sourceP513L4201S2O0 : source (513,4201,2,0) = some P513L4201S2O0.box := by decide +kernel
theorem sourceP513L4207S0O0 : source (513,4207,0,0) = some P513L4207S0O0.box := by decide +kernel
theorem sourceP513L4207S2O0 : source (513,4207,2,0) = some P513L4207S2O0.box := by decide +kernel
theorem sourceP513L4208S2O0 : source (513,4208,2,0) = some P513L4208S2O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (513,4184,3,0) ∨ k = (513,4187,4,0) ∨ k = (513,4188,3,0) ∨ k = (513,4189,2,0) ∨ k = (513,4189,3,0) ∨ k = (513,4192,2,0) ∨ k = (513,4192,3,0) ∨ k = (513,4197,0,0) ∨ k = (513,4197,3,0) ∨ k = (513,4197,4,0) ∨ k = (513,4197,6,0) ∨ k = (513,4197,11,0) ∨ k = (513,4201,2,0) ∨ k = (513,4207,0,0) ∨ k = (513,4207,2,0) ∨ k = (513,4208,2,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0513.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P513L4184S3O0.box = b := Option.some.inj (sourceP513L4184S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0009.rowP513L4184S3O0 p w inside
  · subst k
    have same : P513L4187S4O0.box = b := Option.some.inj (sourceP513L4187S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0009.rowP513L4187S4O0 p w inside
  · subst k
    have same : P513L4188S3O0.box = b := Option.some.inj (sourceP513L4188S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0009.rowP513L4188S3O0 p w inside
  · subst k
    have same : P513L4189S2O0.box = b := Option.some.inj (sourceP513L4189S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0009.rowP513L4189S2O0 p w inside
  · subst k
    have same : P513L4189S3O0.box = b := Option.some.inj (sourceP513L4189S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0009.rowP513L4189S3O0 p w inside
  · subst k
    have same : P513L4192S2O0.box = b := Option.some.inj (sourceP513L4192S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0009.rowP513L4192S2O0 p w inside
  · subst k
    have same : P513L4192S3O0.box = b := Option.some.inj (sourceP513L4192S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0009.rowP513L4192S3O0 p w inside
  · subst k
    have same : P513L4197S0O0.box = b := Option.some.inj (sourceP513L4197S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0009.rowP513L4197S0O0 p w inside
  · subst k
    have same : P513L4197S3O0.box = b := Option.some.inj (sourceP513L4197S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0009.rowP513L4197S3O0 p w inside
  · subst k
    have same : P513L4197S4O0.box = b := Option.some.inj (sourceP513L4197S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0009.rowP513L4197S4O0 p w inside
  · subst k
    have same : P513L4197S6O0.box = b := Option.some.inj (sourceP513L4197S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0009.rowP513L4197S6O0 p w inside
  · subst k
    have same : P513L4197S11O0.box = b := Option.some.inj (sourceP513L4197S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0009.rowP513L4197S11O0 p w inside
  · subst k
    have same : P513L4201S2O0.box = b := Option.some.inj (sourceP513L4201S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0009.rowP513L4201S2O0 p w inside
  · subst k
    have same : P513L4207S0O0.box = b := Option.some.inj (sourceP513L4207S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0009.rowP513L4207S0O0 p w inside
  · subst k
    have same : P513L4207S2O0.box = b := Option.some.inj (sourceP513L4207S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0009.rowP513L4207S2O0 p w inside
  · subst k
    have same : P513L4208S2O0.box = b := Option.some.inj (sourceP513L4208S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0009.rowP513L4208S2O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0513Block0009
