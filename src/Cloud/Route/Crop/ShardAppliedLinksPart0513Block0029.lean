import Cloud.Route.Crop.AppliedLinksPart0513Block0029
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0513Block0029
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((513,7038,1,0),P513L7038S1O0.box),((513,7080,0,0),P513L7080S0O0.box),((513,7091,0,0),P513L7091S0O0.box),((513,7091,1,0),P513L7091S1O0.box),((513,7100,0,0),P513L7100S0O0.box),((513,7149,0,0),P513L7149S0O0.box),((513,7203,0,0),P513L7203S0O0.box),((513,7247,0,0),P513L7247S0O0.box),((513,7247,1,0),P513L7247S1O0.box),((513,7247,2,0),P513L7247S2O0.box),((513,7248,0,0),P513L7248S0O0.box),((513,7271,0,0),P513L7271S0O0.box),((513,7291,1,0),P513L7291S1O0.box),((513,7293,0,0),P513L7293S0O0.box),((513,7308,2,0),P513L7308S2O0.box),((513,7308,3,0),P513L7308S3O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP513L7038S1O0 : source (513,7038,1,0) = some P513L7038S1O0.box := by decide +kernel
theorem sourceP513L7080S0O0 : source (513,7080,0,0) = some P513L7080S0O0.box := by decide +kernel
theorem sourceP513L7091S0O0 : source (513,7091,0,0) = some P513L7091S0O0.box := by decide +kernel
theorem sourceP513L7091S1O0 : source (513,7091,1,0) = some P513L7091S1O0.box := by decide +kernel
theorem sourceP513L7100S0O0 : source (513,7100,0,0) = some P513L7100S0O0.box := by decide +kernel
theorem sourceP513L7149S0O0 : source (513,7149,0,0) = some P513L7149S0O0.box := by decide +kernel
theorem sourceP513L7203S0O0 : source (513,7203,0,0) = some P513L7203S0O0.box := by decide +kernel
theorem sourceP513L7247S0O0 : source (513,7247,0,0) = some P513L7247S0O0.box := by decide +kernel
theorem sourceP513L7247S1O0 : source (513,7247,1,0) = some P513L7247S1O0.box := by decide +kernel
theorem sourceP513L7247S2O0 : source (513,7247,2,0) = some P513L7247S2O0.box := by decide +kernel
theorem sourceP513L7248S0O0 : source (513,7248,0,0) = some P513L7248S0O0.box := by decide +kernel
theorem sourceP513L7271S0O0 : source (513,7271,0,0) = some P513L7271S0O0.box := by decide +kernel
theorem sourceP513L7291S1O0 : source (513,7291,1,0) = some P513L7291S1O0.box := by decide +kernel
theorem sourceP513L7293S0O0 : source (513,7293,0,0) = some P513L7293S0O0.box := by decide +kernel
theorem sourceP513L7308S2O0 : source (513,7308,2,0) = some P513L7308S2O0.box := by decide +kernel
theorem sourceP513L7308S3O0 : source (513,7308,3,0) = some P513L7308S3O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (513,7038,1,0) ∨ k = (513,7080,0,0) ∨ k = (513,7091,0,0) ∨ k = (513,7091,1,0) ∨ k = (513,7100,0,0) ∨ k = (513,7149,0,0) ∨ k = (513,7203,0,0) ∨ k = (513,7247,0,0) ∨ k = (513,7247,1,0) ∨ k = (513,7247,2,0) ∨ k = (513,7248,0,0) ∨ k = (513,7271,0,0) ∨ k = (513,7291,1,0) ∨ k = (513,7293,0,0) ∨ k = (513,7308,2,0) ∨ k = (513,7308,3,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0513.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P513L7038S1O0.box = b := Option.some.inj (sourceP513L7038S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0029.rowP513L7038S1O0 p w inside
  · subst k
    have same : P513L7080S0O0.box = b := Option.some.inj (sourceP513L7080S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0029.rowP513L7080S0O0 p w inside
  · subst k
    have same : P513L7091S0O0.box = b := Option.some.inj (sourceP513L7091S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0029.rowP513L7091S0O0 p w inside
  · subst k
    have same : P513L7091S1O0.box = b := Option.some.inj (sourceP513L7091S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0029.rowP513L7091S1O0 p w inside
  · subst k
    have same : P513L7100S0O0.box = b := Option.some.inj (sourceP513L7100S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0029.rowP513L7100S0O0 p w inside
  · subst k
    have same : P513L7149S0O0.box = b := Option.some.inj (sourceP513L7149S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0029.rowP513L7149S0O0 p w inside
  · subst k
    have same : P513L7203S0O0.box = b := Option.some.inj (sourceP513L7203S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0029.rowP513L7203S0O0 p w inside
  · subst k
    have same : P513L7247S0O0.box = b := Option.some.inj (sourceP513L7247S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0029.rowP513L7247S0O0 p w inside
  · subst k
    have same : P513L7247S1O0.box = b := Option.some.inj (sourceP513L7247S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0029.rowP513L7247S1O0 p w inside
  · subst k
    have same : P513L7247S2O0.box = b := Option.some.inj (sourceP513L7247S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0029.rowP513L7247S2O0 p w inside
  · subst k
    have same : P513L7248S0O0.box = b := Option.some.inj (sourceP513L7248S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0029.rowP513L7248S0O0 p w inside
  · subst k
    have same : P513L7271S0O0.box = b := Option.some.inj (sourceP513L7271S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0029.rowP513L7271S0O0 p w inside
  · subst k
    have same : P513L7291S1O0.box = b := Option.some.inj (sourceP513L7291S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0029.rowP513L7291S1O0 p w inside
  · subst k
    have same : P513L7293S0O0.box = b := Option.some.inj (sourceP513L7293S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0029.rowP513L7293S0O0 p w inside
  · subst k
    have same : P513L7308S2O0.box = b := Option.some.inj (sourceP513L7308S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0029.rowP513L7308S2O0 p w inside
  · subst k
    have same : P513L7308S3O0.box = b := Option.some.inj (sourceP513L7308S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0029.rowP513L7308S3O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0513Block0029
