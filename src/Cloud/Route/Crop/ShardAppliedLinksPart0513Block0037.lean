import Cloud.Route.Crop.AppliedLinksPart0513Block0037
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0513Block0037
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((513,7972,7,0),P513L7972S7O0.box),((513,7992,2,0),P513L7992S2O0.box),((513,8000,3,0),P513L8000S3O0.box),((513,8000,4,0),P513L8000S4O0.box),((513,8000,6,0),P513L8000S6O0.box),((513,8005,4,0),P513L8005S4O0.box),((513,8005,6,0),P513L8005S6O0.box),((513,8008,1,0),P513L8008S1O0.box),((513,8009,2,0),P513L8009S2O0.box),((513,8012,2,0),P513L8012S2O0.box),((513,8016,8,0),P513L8016S8O0.box),((513,8018,0,0),P513L8018S0O0.box),((513,8022,8,0),P513L8022S8O0.box),((513,8022,10,0),P513L8022S10O0.box),((513,8048,2,0),P513L8048S2O0.box),((513,8052,1,0),P513L8052S1O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP513L7972S7O0 : source (513,7972,7,0) = some P513L7972S7O0.box := by decide +kernel
theorem sourceP513L7992S2O0 : source (513,7992,2,0) = some P513L7992S2O0.box := by decide +kernel
theorem sourceP513L8000S3O0 : source (513,8000,3,0) = some P513L8000S3O0.box := by decide +kernel
theorem sourceP513L8000S4O0 : source (513,8000,4,0) = some P513L8000S4O0.box := by decide +kernel
theorem sourceP513L8000S6O0 : source (513,8000,6,0) = some P513L8000S6O0.box := by decide +kernel
theorem sourceP513L8005S4O0 : source (513,8005,4,0) = some P513L8005S4O0.box := by decide +kernel
theorem sourceP513L8005S6O0 : source (513,8005,6,0) = some P513L8005S6O0.box := by decide +kernel
theorem sourceP513L8008S1O0 : source (513,8008,1,0) = some P513L8008S1O0.box := by decide +kernel
theorem sourceP513L8009S2O0 : source (513,8009,2,0) = some P513L8009S2O0.box := by decide +kernel
theorem sourceP513L8012S2O0 : source (513,8012,2,0) = some P513L8012S2O0.box := by decide +kernel
theorem sourceP513L8016S8O0 : source (513,8016,8,0) = some P513L8016S8O0.box := by decide +kernel
theorem sourceP513L8018S0O0 : source (513,8018,0,0) = some P513L8018S0O0.box := by decide +kernel
theorem sourceP513L8022S8O0 : source (513,8022,8,0) = some P513L8022S8O0.box := by decide +kernel
theorem sourceP513L8022S10O0 : source (513,8022,10,0) = some P513L8022S10O0.box := by decide +kernel
theorem sourceP513L8048S2O0 : source (513,8048,2,0) = some P513L8048S2O0.box := by decide +kernel
theorem sourceP513L8052S1O0 : source (513,8052,1,0) = some P513L8052S1O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (513,7972,7,0) ∨ k = (513,7992,2,0) ∨ k = (513,8000,3,0) ∨ k = (513,8000,4,0) ∨ k = (513,8000,6,0) ∨ k = (513,8005,4,0) ∨ k = (513,8005,6,0) ∨ k = (513,8008,1,0) ∨ k = (513,8009,2,0) ∨ k = (513,8012,2,0) ∨ k = (513,8016,8,0) ∨ k = (513,8018,0,0) ∨ k = (513,8022,8,0) ∨ k = (513,8022,10,0) ∨ k = (513,8048,2,0) ∨ k = (513,8052,1,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0513.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P513L7972S7O0.box = b := Option.some.inj (sourceP513L7972S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0037.rowP513L7972S7O0 p w inside
  · subst k
    have same : P513L7992S2O0.box = b := Option.some.inj (sourceP513L7992S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0037.rowP513L7992S2O0 p w inside
  · subst k
    have same : P513L8000S3O0.box = b := Option.some.inj (sourceP513L8000S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0037.rowP513L8000S3O0 p w inside
  · subst k
    have same : P513L8000S4O0.box = b := Option.some.inj (sourceP513L8000S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0037.rowP513L8000S4O0 p w inside
  · subst k
    have same : P513L8000S6O0.box = b := Option.some.inj (sourceP513L8000S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0037.rowP513L8000S6O0 p w inside
  · subst k
    have same : P513L8005S4O0.box = b := Option.some.inj (sourceP513L8005S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0037.rowP513L8005S4O0 p w inside
  · subst k
    have same : P513L8005S6O0.box = b := Option.some.inj (sourceP513L8005S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0037.rowP513L8005S6O0 p w inside
  · subst k
    have same : P513L8008S1O0.box = b := Option.some.inj (sourceP513L8008S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0037.rowP513L8008S1O0 p w inside
  · subst k
    have same : P513L8009S2O0.box = b := Option.some.inj (sourceP513L8009S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0037.rowP513L8009S2O0 p w inside
  · subst k
    have same : P513L8012S2O0.box = b := Option.some.inj (sourceP513L8012S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0037.rowP513L8012S2O0 p w inside
  · subst k
    have same : P513L8016S8O0.box = b := Option.some.inj (sourceP513L8016S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0037.rowP513L8016S8O0 p w inside
  · subst k
    have same : P513L8018S0O0.box = b := Option.some.inj (sourceP513L8018S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0037.rowP513L8018S0O0 p w inside
  · subst k
    have same : P513L8022S8O0.box = b := Option.some.inj (sourceP513L8022S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0037.rowP513L8022S8O0 p w inside
  · subst k
    have same : P513L8022S10O0.box = b := Option.some.inj (sourceP513L8022S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0037.rowP513L8022S10O0 p w inside
  · subst k
    have same : P513L8048S2O0.box = b := Option.some.inj (sourceP513L8048S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0037.rowP513L8048S2O0 p w inside
  · subst k
    have same : P513L8052S1O0.box = b := Option.some.inj (sourceP513L8052S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0037.rowP513L8052S1O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0513Block0037
