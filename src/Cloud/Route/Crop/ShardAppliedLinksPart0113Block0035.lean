import Cloud.Route.Crop.AppliedLinksPart0113Block0035
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0113Block0035
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((113,3860,0,0),P113L3860S0O0.box),((113,3860,1,0),P113L3860S1O0.box),((113,3860,2,0),P113L3860S2O0.box),((113,3860,3,0),P113L3860S3O0.box),((113,3866,0,0),P113L3866S0O0.box),((113,3866,1,0),P113L3866S1O0.box),((113,3907,1,0),P113L3907S1O0.box),((113,3914,0,0),P113L3914S0O0.box),((113,3914,1,0),P113L3914S1O0.box),((113,3914,2,0),P113L3914S2O0.box),((113,3914,3,0),P113L3914S3O0.box),((113,3914,4,0),P113L3914S4O0.box),((113,3914,5,0),P113L3914S5O0.box),((113,3914,6,0),P113L3914S6O0.box),((113,3914,7,0),P113L3914S7O0.box),((113,3914,8,0),P113L3914S8O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP113L3860S0O0 : source (113,3860,0,0) = some P113L3860S0O0.box := by decide +kernel
theorem sourceP113L3860S1O0 : source (113,3860,1,0) = some P113L3860S1O0.box := by decide +kernel
theorem sourceP113L3860S2O0 : source (113,3860,2,0) = some P113L3860S2O0.box := by decide +kernel
theorem sourceP113L3860S3O0 : source (113,3860,3,0) = some P113L3860S3O0.box := by decide +kernel
theorem sourceP113L3866S0O0 : source (113,3866,0,0) = some P113L3866S0O0.box := by decide +kernel
theorem sourceP113L3866S1O0 : source (113,3866,1,0) = some P113L3866S1O0.box := by decide +kernel
theorem sourceP113L3907S1O0 : source (113,3907,1,0) = some P113L3907S1O0.box := by decide +kernel
theorem sourceP113L3914S0O0 : source (113,3914,0,0) = some P113L3914S0O0.box := by decide +kernel
theorem sourceP113L3914S1O0 : source (113,3914,1,0) = some P113L3914S1O0.box := by decide +kernel
theorem sourceP113L3914S2O0 : source (113,3914,2,0) = some P113L3914S2O0.box := by decide +kernel
theorem sourceP113L3914S3O0 : source (113,3914,3,0) = some P113L3914S3O0.box := by decide +kernel
theorem sourceP113L3914S4O0 : source (113,3914,4,0) = some P113L3914S4O0.box := by decide +kernel
theorem sourceP113L3914S5O0 : source (113,3914,5,0) = some P113L3914S5O0.box := by decide +kernel
theorem sourceP113L3914S6O0 : source (113,3914,6,0) = some P113L3914S6O0.box := by decide +kernel
theorem sourceP113L3914S7O0 : source (113,3914,7,0) = some P113L3914S7O0.box := by decide +kernel
theorem sourceP113L3914S8O0 : source (113,3914,8,0) = some P113L3914S8O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (113,3860,0,0) ∨ k = (113,3860,1,0) ∨ k = (113,3860,2,0) ∨ k = (113,3860,3,0) ∨ k = (113,3866,0,0) ∨ k = (113,3866,1,0) ∨ k = (113,3907,1,0) ∨ k = (113,3914,0,0) ∨ k = (113,3914,1,0) ∨ k = (113,3914,2,0) ∨ k = (113,3914,3,0) ∨ k = (113,3914,4,0) ∨ k = (113,3914,5,0) ∨ k = (113,3914,6,0) ∨ k = (113,3914,7,0) ∨ k = (113,3914,8,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0113.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P113L3860S0O0.box = b := Option.some.inj (sourceP113L3860S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0035.rowP113L3860S0O0 p w inside
  · subst k
    have same : P113L3860S1O0.box = b := Option.some.inj (sourceP113L3860S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0035.rowP113L3860S1O0 p w inside
  · subst k
    have same : P113L3860S2O0.box = b := Option.some.inj (sourceP113L3860S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0035.rowP113L3860S2O0 p w inside
  · subst k
    have same : P113L3860S3O0.box = b := Option.some.inj (sourceP113L3860S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0035.rowP113L3860S3O0 p w inside
  · subst k
    have same : P113L3866S0O0.box = b := Option.some.inj (sourceP113L3866S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0035.rowP113L3866S0O0 p w inside
  · subst k
    have same : P113L3866S1O0.box = b := Option.some.inj (sourceP113L3866S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0035.rowP113L3866S1O0 p w inside
  · subst k
    have same : P113L3907S1O0.box = b := Option.some.inj (sourceP113L3907S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0035.rowP113L3907S1O0 p w inside
  · subst k
    have same : P113L3914S0O0.box = b := Option.some.inj (sourceP113L3914S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0035.rowP113L3914S0O0 p w inside
  · subst k
    have same : P113L3914S1O0.box = b := Option.some.inj (sourceP113L3914S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0035.rowP113L3914S1O0 p w inside
  · subst k
    have same : P113L3914S2O0.box = b := Option.some.inj (sourceP113L3914S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0035.rowP113L3914S2O0 p w inside
  · subst k
    have same : P113L3914S3O0.box = b := Option.some.inj (sourceP113L3914S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0035.rowP113L3914S3O0 p w inside
  · subst k
    have same : P113L3914S4O0.box = b := Option.some.inj (sourceP113L3914S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0035.rowP113L3914S4O0 p w inside
  · subst k
    have same : P113L3914S5O0.box = b := Option.some.inj (sourceP113L3914S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0035.rowP113L3914S5O0 p w inside
  · subst k
    have same : P113L3914S6O0.box = b := Option.some.inj (sourceP113L3914S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0035.rowP113L3914S6O0 p w inside
  · subst k
    have same : P113L3914S7O0.box = b := Option.some.inj (sourceP113L3914S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0035.rowP113L3914S7O0 p w inside
  · subst k
    have same : P113L3914S8O0.box = b := Option.some.inj (sourceP113L3914S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0035.rowP113L3914S8O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0113Block0035
