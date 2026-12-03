import Cloud.Route.Crop.AppliedLinksPart0513Block0039
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0513Block0039
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((513,8080,0,0),P513L8080S0O0.box),((513,8080,1,0),P513L8080S1O0.box),((513,8080,5,0),P513L8080S5O0.box),((513,8082,0,0),P513L8082S0O0.box),((513,8083,0,0),P513L8083S0O0.box),((513,8179,9,0),P513L8179S9O0.box),((513,8206,0,0),P513L8206S0O0.box),((513,8216,0,0),P513L8216S0O0.box),((513,8485,9,0),P513L8485S9O0.box),((513,8508,2,0),P513L8508S2O0.box),((513,8508,5,0),P513L8508S5O0.box),((513,8516,1,0),P513L8516S1O0.box),((513,8516,2,0),P513L8516S2O0.box),((513,8528,0,0),P513L8528S0O0.box),((513,8529,2,0),P513L8529S2O0.box),((513,8531,0,0),P513L8531S0O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP513L8080S0O0 : source (513,8080,0,0) = some P513L8080S0O0.box := by decide +kernel
theorem sourceP513L8080S1O0 : source (513,8080,1,0) = some P513L8080S1O0.box := by decide +kernel
theorem sourceP513L8080S5O0 : source (513,8080,5,0) = some P513L8080S5O0.box := by decide +kernel
theorem sourceP513L8082S0O0 : source (513,8082,0,0) = some P513L8082S0O0.box := by decide +kernel
theorem sourceP513L8083S0O0 : source (513,8083,0,0) = some P513L8083S0O0.box := by decide +kernel
theorem sourceP513L8179S9O0 : source (513,8179,9,0) = some P513L8179S9O0.box := by decide +kernel
theorem sourceP513L8206S0O0 : source (513,8206,0,0) = some P513L8206S0O0.box := by decide +kernel
theorem sourceP513L8216S0O0 : source (513,8216,0,0) = some P513L8216S0O0.box := by decide +kernel
theorem sourceP513L8485S9O0 : source (513,8485,9,0) = some P513L8485S9O0.box := by decide +kernel
theorem sourceP513L8508S2O0 : source (513,8508,2,0) = some P513L8508S2O0.box := by decide +kernel
theorem sourceP513L8508S5O0 : source (513,8508,5,0) = some P513L8508S5O0.box := by decide +kernel
theorem sourceP513L8516S1O0 : source (513,8516,1,0) = some P513L8516S1O0.box := by decide +kernel
theorem sourceP513L8516S2O0 : source (513,8516,2,0) = some P513L8516S2O0.box := by decide +kernel
theorem sourceP513L8528S0O0 : source (513,8528,0,0) = some P513L8528S0O0.box := by decide +kernel
theorem sourceP513L8529S2O0 : source (513,8529,2,0) = some P513L8529S2O0.box := by decide +kernel
theorem sourceP513L8531S0O0 : source (513,8531,0,0) = some P513L8531S0O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (513,8080,0,0) ∨ k = (513,8080,1,0) ∨ k = (513,8080,5,0) ∨ k = (513,8082,0,0) ∨ k = (513,8083,0,0) ∨ k = (513,8179,9,0) ∨ k = (513,8206,0,0) ∨ k = (513,8216,0,0) ∨ k = (513,8485,9,0) ∨ k = (513,8508,2,0) ∨ k = (513,8508,5,0) ∨ k = (513,8516,1,0) ∨ k = (513,8516,2,0) ∨ k = (513,8528,0,0) ∨ k = (513,8529,2,0) ∨ k = (513,8531,0,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0513.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P513L8080S0O0.box = b := Option.some.inj (sourceP513L8080S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0039.rowP513L8080S0O0 p w inside
  · subst k
    have same : P513L8080S1O0.box = b := Option.some.inj (sourceP513L8080S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0039.rowP513L8080S1O0 p w inside
  · subst k
    have same : P513L8080S5O0.box = b := Option.some.inj (sourceP513L8080S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0039.rowP513L8080S5O0 p w inside
  · subst k
    have same : P513L8082S0O0.box = b := Option.some.inj (sourceP513L8082S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0039.rowP513L8082S0O0 p w inside
  · subst k
    have same : P513L8083S0O0.box = b := Option.some.inj (sourceP513L8083S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0039.rowP513L8083S0O0 p w inside
  · subst k
    have same : P513L8179S9O0.box = b := Option.some.inj (sourceP513L8179S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0039.rowP513L8179S9O0 p w inside
  · subst k
    have same : P513L8206S0O0.box = b := Option.some.inj (sourceP513L8206S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0039.rowP513L8206S0O0 p w inside
  · subst k
    have same : P513L8216S0O0.box = b := Option.some.inj (sourceP513L8216S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0039.rowP513L8216S0O0 p w inside
  · subst k
    have same : P513L8485S9O0.box = b := Option.some.inj (sourceP513L8485S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0039.rowP513L8485S9O0 p w inside
  · subst k
    have same : P513L8508S2O0.box = b := Option.some.inj (sourceP513L8508S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0039.rowP513L8508S2O0 p w inside
  · subst k
    have same : P513L8508S5O0.box = b := Option.some.inj (sourceP513L8508S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0039.rowP513L8508S5O0 p w inside
  · subst k
    have same : P513L8516S1O0.box = b := Option.some.inj (sourceP513L8516S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0039.rowP513L8516S1O0 p w inside
  · subst k
    have same : P513L8516S2O0.box = b := Option.some.inj (sourceP513L8516S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0039.rowP513L8516S2O0 p w inside
  · subst k
    have same : P513L8528S0O0.box = b := Option.some.inj (sourceP513L8528S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0039.rowP513L8528S0O0 p w inside
  · subst k
    have same : P513L8529S2O0.box = b := Option.some.inj (sourceP513L8529S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0039.rowP513L8529S2O0 p w inside
  · subst k
    have same : P513L8531S0O0.box = b := Option.some.inj (sourceP513L8531S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0039.rowP513L8531S0O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0513Block0039
