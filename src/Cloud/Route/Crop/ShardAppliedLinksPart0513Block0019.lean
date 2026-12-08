import Cloud.Route.Crop.AppliedLinksPart0513Block0019
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0513Block0019
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((513,6474,1,0),P513L6474S1O0.box),((513,6474,2,0),P513L6474S2O0.box),((513,6503,0,0),P513L6503S0O0.box),((513,6509,0,0),P513L6509S0O0.box),((513,6509,5,0),P513L6509S5O0.box),((513,6509,6,0),P513L6509S6O0.box),((513,6509,7,0),P513L6509S7O0.box),((513,6509,12,0),P513L6509S12O0.box),((513,6509,13,0),P513L6509S13O0.box),((513,6509,17,0),P513L6509S17O0.box),((513,6509,18,0),P513L6509S18O0.box),((513,6558,0,0),P513L6558S0O0.box),((513,6558,4,0),P513L6558S4O0.box),((513,6558,5,0),P513L6558S5O0.box),((513,6558,8,0),P513L6558S8O0.box),((513,6558,9,0),P513L6558S9O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP513L6474S1O0 : source (513,6474,1,0) = some P513L6474S1O0.box := by decide +kernel
theorem sourceP513L6474S2O0 : source (513,6474,2,0) = some P513L6474S2O0.box := by decide +kernel
theorem sourceP513L6503S0O0 : source (513,6503,0,0) = some P513L6503S0O0.box := by decide +kernel
theorem sourceP513L6509S0O0 : source (513,6509,0,0) = some P513L6509S0O0.box := by decide +kernel
theorem sourceP513L6509S5O0 : source (513,6509,5,0) = some P513L6509S5O0.box := by decide +kernel
theorem sourceP513L6509S6O0 : source (513,6509,6,0) = some P513L6509S6O0.box := by decide +kernel
theorem sourceP513L6509S7O0 : source (513,6509,7,0) = some P513L6509S7O0.box := by decide +kernel
theorem sourceP513L6509S12O0 : source (513,6509,12,0) = some P513L6509S12O0.box := by decide +kernel
theorem sourceP513L6509S13O0 : source (513,6509,13,0) = some P513L6509S13O0.box := by decide +kernel
theorem sourceP513L6509S17O0 : source (513,6509,17,0) = some P513L6509S17O0.box := by decide +kernel
theorem sourceP513L6509S18O0 : source (513,6509,18,0) = some P513L6509S18O0.box := by decide +kernel
theorem sourceP513L6558S0O0 : source (513,6558,0,0) = some P513L6558S0O0.box := by decide +kernel
theorem sourceP513L6558S4O0 : source (513,6558,4,0) = some P513L6558S4O0.box := by decide +kernel
theorem sourceP513L6558S5O0 : source (513,6558,5,0) = some P513L6558S5O0.box := by decide +kernel
theorem sourceP513L6558S8O0 : source (513,6558,8,0) = some P513L6558S8O0.box := by decide +kernel
theorem sourceP513L6558S9O0 : source (513,6558,9,0) = some P513L6558S9O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (513,6474,1,0) ∨ k = (513,6474,2,0) ∨ k = (513,6503,0,0) ∨ k = (513,6509,0,0) ∨ k = (513,6509,5,0) ∨ k = (513,6509,6,0) ∨ k = (513,6509,7,0) ∨ k = (513,6509,12,0) ∨ k = (513,6509,13,0) ∨ k = (513,6509,17,0) ∨ k = (513,6509,18,0) ∨ k = (513,6558,0,0) ∨ k = (513,6558,4,0) ∨ k = (513,6558,5,0) ∨ k = (513,6558,8,0) ∨ k = (513,6558,9,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0513.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P513L6474S1O0.box = b := Option.some.inj (sourceP513L6474S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0019.rowP513L6474S1O0 p w inside
  · subst k
    have same : P513L6474S2O0.box = b := Option.some.inj (sourceP513L6474S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0019.rowP513L6474S2O0 p w inside
  · subst k
    have same : P513L6503S0O0.box = b := Option.some.inj (sourceP513L6503S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0019.rowP513L6503S0O0 p w inside
  · subst k
    have same : P513L6509S0O0.box = b := Option.some.inj (sourceP513L6509S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0019.rowP513L6509S0O0 p w inside
  · subst k
    have same : P513L6509S5O0.box = b := Option.some.inj (sourceP513L6509S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0019.rowP513L6509S5O0 p w inside
  · subst k
    have same : P513L6509S6O0.box = b := Option.some.inj (sourceP513L6509S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0019.rowP513L6509S6O0 p w inside
  · subst k
    have same : P513L6509S7O0.box = b := Option.some.inj (sourceP513L6509S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0019.rowP513L6509S7O0 p w inside
  · subst k
    have same : P513L6509S12O0.box = b := Option.some.inj (sourceP513L6509S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0019.rowP513L6509S12O0 p w inside
  · subst k
    have same : P513L6509S13O0.box = b := Option.some.inj (sourceP513L6509S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0019.rowP513L6509S13O0 p w inside
  · subst k
    have same : P513L6509S17O0.box = b := Option.some.inj (sourceP513L6509S17O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0019.rowP513L6509S17O0 p w inside
  · subst k
    have same : P513L6509S18O0.box = b := Option.some.inj (sourceP513L6509S18O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0019.rowP513L6509S18O0 p w inside
  · subst k
    have same : P513L6558S0O0.box = b := Option.some.inj (sourceP513L6558S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0019.rowP513L6558S0O0 p w inside
  · subst k
    have same : P513L6558S4O0.box = b := Option.some.inj (sourceP513L6558S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0019.rowP513L6558S4O0 p w inside
  · subst k
    have same : P513L6558S5O0.box = b := Option.some.inj (sourceP513L6558S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0019.rowP513L6558S5O0 p w inside
  · subst k
    have same : P513L6558S8O0.box = b := Option.some.inj (sourceP513L6558S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0019.rowP513L6558S8O0 p w inside
  · subst k
    have same : P513L6558S9O0.box = b := Option.some.inj (sourceP513L6558S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0019.rowP513L6558S9O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0513Block0019
