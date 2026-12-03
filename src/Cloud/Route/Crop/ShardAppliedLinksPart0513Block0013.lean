import Cloud.Route.Crop.AppliedLinksPart0513Block0013
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0513Block0013
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((513,4680,2,0),P513L4680S2O0.box),((513,4683,1,0),P513L4683S1O0.box),((513,4683,2,0),P513L4683S2O0.box),((513,4716,1,0),P513L4716S1O0.box),((513,4720,1,0),P513L4720S1O0.box),((513,4728,2,0),P513L4728S2O0.box),((513,4738,0,0),P513L4738S0O0.box),((513,4738,1,0),P513L4738S1O0.box),((513,4738,4,0),P513L4738S4O0.box),((513,4738,5,0),P513L4738S5O0.box),((513,4750,1,0),P513L4750S1O0.box),((513,4750,4,0),P513L4750S4O0.box),((513,4754,0,0),P513L4754S0O0.box),((513,4754,1,0),P513L4754S1O0.box),((513,4772,0,0),P513L4772S0O0.box),((513,4775,0,0),P513L4775S0O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP513L4680S2O0 : source (513,4680,2,0) = some P513L4680S2O0.box := by decide +kernel
theorem sourceP513L4683S1O0 : source (513,4683,1,0) = some P513L4683S1O0.box := by decide +kernel
theorem sourceP513L4683S2O0 : source (513,4683,2,0) = some P513L4683S2O0.box := by decide +kernel
theorem sourceP513L4716S1O0 : source (513,4716,1,0) = some P513L4716S1O0.box := by decide +kernel
theorem sourceP513L4720S1O0 : source (513,4720,1,0) = some P513L4720S1O0.box := by decide +kernel
theorem sourceP513L4728S2O0 : source (513,4728,2,0) = some P513L4728S2O0.box := by decide +kernel
theorem sourceP513L4738S0O0 : source (513,4738,0,0) = some P513L4738S0O0.box := by decide +kernel
theorem sourceP513L4738S1O0 : source (513,4738,1,0) = some P513L4738S1O0.box := by decide +kernel
theorem sourceP513L4738S4O0 : source (513,4738,4,0) = some P513L4738S4O0.box := by decide +kernel
theorem sourceP513L4738S5O0 : source (513,4738,5,0) = some P513L4738S5O0.box := by decide +kernel
theorem sourceP513L4750S1O0 : source (513,4750,1,0) = some P513L4750S1O0.box := by decide +kernel
theorem sourceP513L4750S4O0 : source (513,4750,4,0) = some P513L4750S4O0.box := by decide +kernel
theorem sourceP513L4754S0O0 : source (513,4754,0,0) = some P513L4754S0O0.box := by decide +kernel
theorem sourceP513L4754S1O0 : source (513,4754,1,0) = some P513L4754S1O0.box := by decide +kernel
theorem sourceP513L4772S0O0 : source (513,4772,0,0) = some P513L4772S0O0.box := by decide +kernel
theorem sourceP513L4775S0O0 : source (513,4775,0,0) = some P513L4775S0O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (513,4680,2,0) ∨ k = (513,4683,1,0) ∨ k = (513,4683,2,0) ∨ k = (513,4716,1,0) ∨ k = (513,4720,1,0) ∨ k = (513,4728,2,0) ∨ k = (513,4738,0,0) ∨ k = (513,4738,1,0) ∨ k = (513,4738,4,0) ∨ k = (513,4738,5,0) ∨ k = (513,4750,1,0) ∨ k = (513,4750,4,0) ∨ k = (513,4754,0,0) ∨ k = (513,4754,1,0) ∨ k = (513,4772,0,0) ∨ k = (513,4775,0,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0513.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P513L4680S2O0.box = b := Option.some.inj (sourceP513L4680S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0013.rowP513L4680S2O0 p w inside
  · subst k
    have same : P513L4683S1O0.box = b := Option.some.inj (sourceP513L4683S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0013.rowP513L4683S1O0 p w inside
  · subst k
    have same : P513L4683S2O0.box = b := Option.some.inj (sourceP513L4683S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0013.rowP513L4683S2O0 p w inside
  · subst k
    have same : P513L4716S1O0.box = b := Option.some.inj (sourceP513L4716S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0013.rowP513L4716S1O0 p w inside
  · subst k
    have same : P513L4720S1O0.box = b := Option.some.inj (sourceP513L4720S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0013.rowP513L4720S1O0 p w inside
  · subst k
    have same : P513L4728S2O0.box = b := Option.some.inj (sourceP513L4728S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0013.rowP513L4728S2O0 p w inside
  · subst k
    have same : P513L4738S0O0.box = b := Option.some.inj (sourceP513L4738S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0013.rowP513L4738S0O0 p w inside
  · subst k
    have same : P513L4738S1O0.box = b := Option.some.inj (sourceP513L4738S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0013.rowP513L4738S1O0 p w inside
  · subst k
    have same : P513L4738S4O0.box = b := Option.some.inj (sourceP513L4738S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0013.rowP513L4738S4O0 p w inside
  · subst k
    have same : P513L4738S5O0.box = b := Option.some.inj (sourceP513L4738S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0013.rowP513L4738S5O0 p w inside
  · subst k
    have same : P513L4750S1O0.box = b := Option.some.inj (sourceP513L4750S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0013.rowP513L4750S1O0 p w inside
  · subst k
    have same : P513L4750S4O0.box = b := Option.some.inj (sourceP513L4750S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0013.rowP513L4750S4O0 p w inside
  · subst k
    have same : P513L4754S0O0.box = b := Option.some.inj (sourceP513L4754S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0013.rowP513L4754S0O0 p w inside
  · subst k
    have same : P513L4754S1O0.box = b := Option.some.inj (sourceP513L4754S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0013.rowP513L4754S1O0 p w inside
  · subst k
    have same : P513L4772S0O0.box = b := Option.some.inj (sourceP513L4772S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0013.rowP513L4772S0O0 p w inside
  · subst k
    have same : P513L4775S0O0.box = b := Option.some.inj (sourceP513L4775S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0013.rowP513L4775S0O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0513Block0013
