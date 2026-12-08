import Cloud.Route.Crop.AppliedLinksPart0513Block0022
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0513Block0022
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((513,6713,9,0),P513L6713S9O0.box),((513,6713,10,0),P513L6713S10O0.box),((513,6713,11,0),P513L6713S11O0.box),((513,6713,12,0),P513L6713S12O0.box),((513,6713,13,0),P513L6713S13O0.box),((513,6724,2,0),P513L6724S2O0.box),((513,6724,5,0),P513L6724S5O0.box),((513,6724,6,0),P513L6724S6O0.box),((513,6725,7,0),P513L6725S7O0.box),((513,6725,8,0),P513L6725S8O0.box),((513,6734,2,0),P513L6734S2O0.box),((513,6735,0,0),P513L6735S0O0.box),((513,6736,2,0),P513L6736S2O0.box),((513,6755,0,0),P513L6755S0O0.box),((513,6763,0,0),P513L6763S0O0.box),((513,6797,0,0),P513L6797S0O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP513L6713S9O0 : source (513,6713,9,0) = some P513L6713S9O0.box := by decide +kernel
theorem sourceP513L6713S10O0 : source (513,6713,10,0) = some P513L6713S10O0.box := by decide +kernel
theorem sourceP513L6713S11O0 : source (513,6713,11,0) = some P513L6713S11O0.box := by decide +kernel
theorem sourceP513L6713S12O0 : source (513,6713,12,0) = some P513L6713S12O0.box := by decide +kernel
theorem sourceP513L6713S13O0 : source (513,6713,13,0) = some P513L6713S13O0.box := by decide +kernel
theorem sourceP513L6724S2O0 : source (513,6724,2,0) = some P513L6724S2O0.box := by decide +kernel
theorem sourceP513L6724S5O0 : source (513,6724,5,0) = some P513L6724S5O0.box := by decide +kernel
theorem sourceP513L6724S6O0 : source (513,6724,6,0) = some P513L6724S6O0.box := by decide +kernel
theorem sourceP513L6725S7O0 : source (513,6725,7,0) = some P513L6725S7O0.box := by decide +kernel
theorem sourceP513L6725S8O0 : source (513,6725,8,0) = some P513L6725S8O0.box := by decide +kernel
theorem sourceP513L6734S2O0 : source (513,6734,2,0) = some P513L6734S2O0.box := by decide +kernel
theorem sourceP513L6735S0O0 : source (513,6735,0,0) = some P513L6735S0O0.box := by decide +kernel
theorem sourceP513L6736S2O0 : source (513,6736,2,0) = some P513L6736S2O0.box := by decide +kernel
theorem sourceP513L6755S0O0 : source (513,6755,0,0) = some P513L6755S0O0.box := by decide +kernel
theorem sourceP513L6763S0O0 : source (513,6763,0,0) = some P513L6763S0O0.box := by decide +kernel
theorem sourceP513L6797S0O0 : source (513,6797,0,0) = some P513L6797S0O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (513,6713,9,0) ∨ k = (513,6713,10,0) ∨ k = (513,6713,11,0) ∨ k = (513,6713,12,0) ∨ k = (513,6713,13,0) ∨ k = (513,6724,2,0) ∨ k = (513,6724,5,0) ∨ k = (513,6724,6,0) ∨ k = (513,6725,7,0) ∨ k = (513,6725,8,0) ∨ k = (513,6734,2,0) ∨ k = (513,6735,0,0) ∨ k = (513,6736,2,0) ∨ k = (513,6755,0,0) ∨ k = (513,6763,0,0) ∨ k = (513,6797,0,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0513.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P513L6713S9O0.box = b := Option.some.inj (sourceP513L6713S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0022.rowP513L6713S9O0 p w inside
  · subst k
    have same : P513L6713S10O0.box = b := Option.some.inj (sourceP513L6713S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0022.rowP513L6713S10O0 p w inside
  · subst k
    have same : P513L6713S11O0.box = b := Option.some.inj (sourceP513L6713S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0022.rowP513L6713S11O0 p w inside
  · subst k
    have same : P513L6713S12O0.box = b := Option.some.inj (sourceP513L6713S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0022.rowP513L6713S12O0 p w inside
  · subst k
    have same : P513L6713S13O0.box = b := Option.some.inj (sourceP513L6713S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0022.rowP513L6713S13O0 p w inside
  · subst k
    have same : P513L6724S2O0.box = b := Option.some.inj (sourceP513L6724S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0022.rowP513L6724S2O0 p w inside
  · subst k
    have same : P513L6724S5O0.box = b := Option.some.inj (sourceP513L6724S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0022.rowP513L6724S5O0 p w inside
  · subst k
    have same : P513L6724S6O0.box = b := Option.some.inj (sourceP513L6724S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0022.rowP513L6724S6O0 p w inside
  · subst k
    have same : P513L6725S7O0.box = b := Option.some.inj (sourceP513L6725S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0022.rowP513L6725S7O0 p w inside
  · subst k
    have same : P513L6725S8O0.box = b := Option.some.inj (sourceP513L6725S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0022.rowP513L6725S8O0 p w inside
  · subst k
    have same : P513L6734S2O0.box = b := Option.some.inj (sourceP513L6734S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0022.rowP513L6734S2O0 p w inside
  · subst k
    have same : P513L6735S0O0.box = b := Option.some.inj (sourceP513L6735S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0022.rowP513L6735S0O0 p w inside
  · subst k
    have same : P513L6736S2O0.box = b := Option.some.inj (sourceP513L6736S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0022.rowP513L6736S2O0 p w inside
  · subst k
    have same : P513L6755S0O0.box = b := Option.some.inj (sourceP513L6755S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0022.rowP513L6755S0O0 p w inside
  · subst k
    have same : P513L6763S0O0.box = b := Option.some.inj (sourceP513L6763S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0022.rowP513L6763S0O0 p w inside
  · subst k
    have same : P513L6797S0O0.box = b := Option.some.inj (sourceP513L6797S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0022.rowP513L6797S0O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0513Block0022
