import Cloud.Route.Crop.AppliedLinksPart0513Block0028
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0513Block0028
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((513,6944,3,0),P513L6944S3O0.box),((513,6953,0,0),P513L6953S0O0.box),((513,6993,1,0),P513L6993S1O0.box),((513,6993,7,0),P513L6993S7O0.box),((513,6995,0,0),P513L6995S0O0.box),((513,6995,6,0),P513L6995S6O0.box),((513,6995,7,0),P513L6995S7O0.box),((513,6995,8,0),P513L6995S8O0.box),((513,6996,7,0),P513L6996S7O0.box),((513,7000,4,0),P513L7000S4O0.box),((513,7003,4,0),P513L7003S4O0.box),((513,7013,0,0),P513L7013S0O0.box),((513,7016,2,0),P513L7016S2O0.box),((513,7017,0,0),P513L7017S0O0.box),((513,7017,4,0),P513L7017S4O0.box),((513,7034,0,0),P513L7034S0O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP513L6944S3O0 : source (513,6944,3,0) = some P513L6944S3O0.box := by decide +kernel
theorem sourceP513L6953S0O0 : source (513,6953,0,0) = some P513L6953S0O0.box := by decide +kernel
theorem sourceP513L6993S1O0 : source (513,6993,1,0) = some P513L6993S1O0.box := by decide +kernel
theorem sourceP513L6993S7O0 : source (513,6993,7,0) = some P513L6993S7O0.box := by decide +kernel
theorem sourceP513L6995S0O0 : source (513,6995,0,0) = some P513L6995S0O0.box := by decide +kernel
theorem sourceP513L6995S6O0 : source (513,6995,6,0) = some P513L6995S6O0.box := by decide +kernel
theorem sourceP513L6995S7O0 : source (513,6995,7,0) = some P513L6995S7O0.box := by decide +kernel
theorem sourceP513L6995S8O0 : source (513,6995,8,0) = some P513L6995S8O0.box := by decide +kernel
theorem sourceP513L6996S7O0 : source (513,6996,7,0) = some P513L6996S7O0.box := by decide +kernel
theorem sourceP513L7000S4O0 : source (513,7000,4,0) = some P513L7000S4O0.box := by decide +kernel
theorem sourceP513L7003S4O0 : source (513,7003,4,0) = some P513L7003S4O0.box := by decide +kernel
theorem sourceP513L7013S0O0 : source (513,7013,0,0) = some P513L7013S0O0.box := by decide +kernel
theorem sourceP513L7016S2O0 : source (513,7016,2,0) = some P513L7016S2O0.box := by decide +kernel
theorem sourceP513L7017S0O0 : source (513,7017,0,0) = some P513L7017S0O0.box := by decide +kernel
theorem sourceP513L7017S4O0 : source (513,7017,4,0) = some P513L7017S4O0.box := by decide +kernel
theorem sourceP513L7034S0O0 : source (513,7034,0,0) = some P513L7034S0O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (513,6944,3,0) ∨ k = (513,6953,0,0) ∨ k = (513,6993,1,0) ∨ k = (513,6993,7,0) ∨ k = (513,6995,0,0) ∨ k = (513,6995,6,0) ∨ k = (513,6995,7,0) ∨ k = (513,6995,8,0) ∨ k = (513,6996,7,0) ∨ k = (513,7000,4,0) ∨ k = (513,7003,4,0) ∨ k = (513,7013,0,0) ∨ k = (513,7016,2,0) ∨ k = (513,7017,0,0) ∨ k = (513,7017,4,0) ∨ k = (513,7034,0,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0513.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P513L6944S3O0.box = b := Option.some.inj (sourceP513L6944S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0028.rowP513L6944S3O0 p w inside
  · subst k
    have same : P513L6953S0O0.box = b := Option.some.inj (sourceP513L6953S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0028.rowP513L6953S0O0 p w inside
  · subst k
    have same : P513L6993S1O0.box = b := Option.some.inj (sourceP513L6993S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0028.rowP513L6993S1O0 p w inside
  · subst k
    have same : P513L6993S7O0.box = b := Option.some.inj (sourceP513L6993S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0028.rowP513L6993S7O0 p w inside
  · subst k
    have same : P513L6995S0O0.box = b := Option.some.inj (sourceP513L6995S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0028.rowP513L6995S0O0 p w inside
  · subst k
    have same : P513L6995S6O0.box = b := Option.some.inj (sourceP513L6995S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0028.rowP513L6995S6O0 p w inside
  · subst k
    have same : P513L6995S7O0.box = b := Option.some.inj (sourceP513L6995S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0028.rowP513L6995S7O0 p w inside
  · subst k
    have same : P513L6995S8O0.box = b := Option.some.inj (sourceP513L6995S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0028.rowP513L6995S8O0 p w inside
  · subst k
    have same : P513L6996S7O0.box = b := Option.some.inj (sourceP513L6996S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0028.rowP513L6996S7O0 p w inside
  · subst k
    have same : P513L7000S4O0.box = b := Option.some.inj (sourceP513L7000S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0028.rowP513L7000S4O0 p w inside
  · subst k
    have same : P513L7003S4O0.box = b := Option.some.inj (sourceP513L7003S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0028.rowP513L7003S4O0 p w inside
  · subst k
    have same : P513L7013S0O0.box = b := Option.some.inj (sourceP513L7013S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0028.rowP513L7013S0O0 p w inside
  · subst k
    have same : P513L7016S2O0.box = b := Option.some.inj (sourceP513L7016S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0028.rowP513L7016S2O0 p w inside
  · subst k
    have same : P513L7017S0O0.box = b := Option.some.inj (sourceP513L7017S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0028.rowP513L7017S0O0 p w inside
  · subst k
    have same : P513L7017S4O0.box = b := Option.some.inj (sourceP513L7017S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0028.rowP513L7017S4O0 p w inside
  · subst k
    have same : P513L7034S0O0.box = b := Option.some.inj (sourceP513L7034S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0028.rowP513L7034S0O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0513Block0028
