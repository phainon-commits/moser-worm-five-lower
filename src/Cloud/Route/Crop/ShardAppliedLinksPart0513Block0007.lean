import Cloud.Route.Crop.AppliedLinksPart0513Block0007
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0513Block0007
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((513,4012,0,0),P513L4012S0O0.box),((513,4012,2,0),P513L4012S2O0.box),((513,4016,1,0),P513L4016S1O0.box),((513,4016,4,0),P513L4016S4O0.box),((513,4016,5,0),P513L4016S5O0.box),((513,4017,1,0),P513L4017S1O0.box),((513,4017,4,0),P513L4017S4O0.box),((513,4021,0,0),P513L4021S0O0.box),((513,4040,2,0),P513L4040S2O0.box),((513,4040,7,0),P513L4040S7O0.box),((513,4042,1,0),P513L4042S1O0.box),((513,4042,5,0),P513L4042S5O0.box),((513,4042,6,0),P513L4042S6O0.box),((513,4042,7,0),P513L4042S7O0.box),((513,4061,1,0),P513L4061S1O0.box),((513,4066,0,0),P513L4066S0O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP513L4012S0O0 : source (513,4012,0,0) = some P513L4012S0O0.box := by decide +kernel
theorem sourceP513L4012S2O0 : source (513,4012,2,0) = some P513L4012S2O0.box := by decide +kernel
theorem sourceP513L4016S1O0 : source (513,4016,1,0) = some P513L4016S1O0.box := by decide +kernel
theorem sourceP513L4016S4O0 : source (513,4016,4,0) = some P513L4016S4O0.box := by decide +kernel
theorem sourceP513L4016S5O0 : source (513,4016,5,0) = some P513L4016S5O0.box := by decide +kernel
theorem sourceP513L4017S1O0 : source (513,4017,1,0) = some P513L4017S1O0.box := by decide +kernel
theorem sourceP513L4017S4O0 : source (513,4017,4,0) = some P513L4017S4O0.box := by decide +kernel
theorem sourceP513L4021S0O0 : source (513,4021,0,0) = some P513L4021S0O0.box := by decide +kernel
theorem sourceP513L4040S2O0 : source (513,4040,2,0) = some P513L4040S2O0.box := by decide +kernel
theorem sourceP513L4040S7O0 : source (513,4040,7,0) = some P513L4040S7O0.box := by decide +kernel
theorem sourceP513L4042S1O0 : source (513,4042,1,0) = some P513L4042S1O0.box := by decide +kernel
theorem sourceP513L4042S5O0 : source (513,4042,5,0) = some P513L4042S5O0.box := by decide +kernel
theorem sourceP513L4042S6O0 : source (513,4042,6,0) = some P513L4042S6O0.box := by decide +kernel
theorem sourceP513L4042S7O0 : source (513,4042,7,0) = some P513L4042S7O0.box := by decide +kernel
theorem sourceP513L4061S1O0 : source (513,4061,1,0) = some P513L4061S1O0.box := by decide +kernel
theorem sourceP513L4066S0O0 : source (513,4066,0,0) = some P513L4066S0O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (513,4012,0,0) ∨ k = (513,4012,2,0) ∨ k = (513,4016,1,0) ∨ k = (513,4016,4,0) ∨ k = (513,4016,5,0) ∨ k = (513,4017,1,0) ∨ k = (513,4017,4,0) ∨ k = (513,4021,0,0) ∨ k = (513,4040,2,0) ∨ k = (513,4040,7,0) ∨ k = (513,4042,1,0) ∨ k = (513,4042,5,0) ∨ k = (513,4042,6,0) ∨ k = (513,4042,7,0) ∨ k = (513,4061,1,0) ∨ k = (513,4066,0,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0513.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P513L4012S0O0.box = b := Option.some.inj (sourceP513L4012S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0007.rowP513L4012S0O0 p w inside
  · subst k
    have same : P513L4012S2O0.box = b := Option.some.inj (sourceP513L4012S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0007.rowP513L4012S2O0 p w inside
  · subst k
    have same : P513L4016S1O0.box = b := Option.some.inj (sourceP513L4016S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0007.rowP513L4016S1O0 p w inside
  · subst k
    have same : P513L4016S4O0.box = b := Option.some.inj (sourceP513L4016S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0007.rowP513L4016S4O0 p w inside
  · subst k
    have same : P513L4016S5O0.box = b := Option.some.inj (sourceP513L4016S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0007.rowP513L4016S5O0 p w inside
  · subst k
    have same : P513L4017S1O0.box = b := Option.some.inj (sourceP513L4017S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0007.rowP513L4017S1O0 p w inside
  · subst k
    have same : P513L4017S4O0.box = b := Option.some.inj (sourceP513L4017S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0007.rowP513L4017S4O0 p w inside
  · subst k
    have same : P513L4021S0O0.box = b := Option.some.inj (sourceP513L4021S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0007.rowP513L4021S0O0 p w inside
  · subst k
    have same : P513L4040S2O0.box = b := Option.some.inj (sourceP513L4040S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0007.rowP513L4040S2O0 p w inside
  · subst k
    have same : P513L4040S7O0.box = b := Option.some.inj (sourceP513L4040S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0007.rowP513L4040S7O0 p w inside
  · subst k
    have same : P513L4042S1O0.box = b := Option.some.inj (sourceP513L4042S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0007.rowP513L4042S1O0 p w inside
  · subst k
    have same : P513L4042S5O0.box = b := Option.some.inj (sourceP513L4042S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0007.rowP513L4042S5O0 p w inside
  · subst k
    have same : P513L4042S6O0.box = b := Option.some.inj (sourceP513L4042S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0007.rowP513L4042S6O0 p w inside
  · subst k
    have same : P513L4042S7O0.box = b := Option.some.inj (sourceP513L4042S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0007.rowP513L4042S7O0 p w inside
  · subst k
    have same : P513L4061S1O0.box = b := Option.some.inj (sourceP513L4061S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0007.rowP513L4061S1O0 p w inside
  · subst k
    have same : P513L4066S0O0.box = b := Option.some.inj (sourceP513L4066S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0007.rowP513L4066S0O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0513Block0007
