import Cloud.Route.Crop.AppliedLinksPart0113Block0025
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0113Block0025
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((113,2783,3,0),P113L2783S3O0.box),((113,2783,4,0),P113L2783S4O0.box),((113,2783,5,0),P113L2783S5O0.box),((113,2783,6,0),P113L2783S6O0.box),((113,2783,7,0),P113L2783S7O0.box),((113,2785,0,0),P113L2785S0O0.box),((113,2785,1,0),P113L2785S1O0.box),((113,2785,2,0),P113L2785S2O0.box),((113,2785,4,0),P113L2785S4O0.box),((113,2785,5,0),P113L2785S5O0.box),((113,2785,6,0),P113L2785S6O0.box),((113,2785,7,0),P113L2785S7O0.box),((113,2785,8,0),P113L2785S8O0.box),((113,2785,9,0),P113L2785S9O0.box),((113,2786,5,0),P113L2786S5O0.box),((113,2811,4,0),P113L2811S4O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP113L2783S3O0 : source (113,2783,3,0) = some P113L2783S3O0.box := by decide +kernel
theorem sourceP113L2783S4O0 : source (113,2783,4,0) = some P113L2783S4O0.box := by decide +kernel
theorem sourceP113L2783S5O0 : source (113,2783,5,0) = some P113L2783S5O0.box := by decide +kernel
theorem sourceP113L2783S6O0 : source (113,2783,6,0) = some P113L2783S6O0.box := by decide +kernel
theorem sourceP113L2783S7O0 : source (113,2783,7,0) = some P113L2783S7O0.box := by decide +kernel
theorem sourceP113L2785S0O0 : source (113,2785,0,0) = some P113L2785S0O0.box := by decide +kernel
theorem sourceP113L2785S1O0 : source (113,2785,1,0) = some P113L2785S1O0.box := by decide +kernel
theorem sourceP113L2785S2O0 : source (113,2785,2,0) = some P113L2785S2O0.box := by decide +kernel
theorem sourceP113L2785S4O0 : source (113,2785,4,0) = some P113L2785S4O0.box := by decide +kernel
theorem sourceP113L2785S5O0 : source (113,2785,5,0) = some P113L2785S5O0.box := by decide +kernel
theorem sourceP113L2785S6O0 : source (113,2785,6,0) = some P113L2785S6O0.box := by decide +kernel
theorem sourceP113L2785S7O0 : source (113,2785,7,0) = some P113L2785S7O0.box := by decide +kernel
theorem sourceP113L2785S8O0 : source (113,2785,8,0) = some P113L2785S8O0.box := by decide +kernel
theorem sourceP113L2785S9O0 : source (113,2785,9,0) = some P113L2785S9O0.box := by decide +kernel
theorem sourceP113L2786S5O0 : source (113,2786,5,0) = some P113L2786S5O0.box := by decide +kernel
theorem sourceP113L2811S4O0 : source (113,2811,4,0) = some P113L2811S4O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (113,2783,3,0) ∨ k = (113,2783,4,0) ∨ k = (113,2783,5,0) ∨ k = (113,2783,6,0) ∨ k = (113,2783,7,0) ∨ k = (113,2785,0,0) ∨ k = (113,2785,1,0) ∨ k = (113,2785,2,0) ∨ k = (113,2785,4,0) ∨ k = (113,2785,5,0) ∨ k = (113,2785,6,0) ∨ k = (113,2785,7,0) ∨ k = (113,2785,8,0) ∨ k = (113,2785,9,0) ∨ k = (113,2786,5,0) ∨ k = (113,2811,4,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0113.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P113L2783S3O0.box = b := Option.some.inj (sourceP113L2783S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0025.rowP113L2783S3O0 p w inside
  · subst k
    have same : P113L2783S4O0.box = b := Option.some.inj (sourceP113L2783S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0025.rowP113L2783S4O0 p w inside
  · subst k
    have same : P113L2783S5O0.box = b := Option.some.inj (sourceP113L2783S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0025.rowP113L2783S5O0 p w inside
  · subst k
    have same : P113L2783S6O0.box = b := Option.some.inj (sourceP113L2783S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0025.rowP113L2783S6O0 p w inside
  · subst k
    have same : P113L2783S7O0.box = b := Option.some.inj (sourceP113L2783S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0025.rowP113L2783S7O0 p w inside
  · subst k
    have same : P113L2785S0O0.box = b := Option.some.inj (sourceP113L2785S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0025.rowP113L2785S0O0 p w inside
  · subst k
    have same : P113L2785S1O0.box = b := Option.some.inj (sourceP113L2785S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0025.rowP113L2785S1O0 p w inside
  · subst k
    have same : P113L2785S2O0.box = b := Option.some.inj (sourceP113L2785S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0025.rowP113L2785S2O0 p w inside
  · subst k
    have same : P113L2785S4O0.box = b := Option.some.inj (sourceP113L2785S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0025.rowP113L2785S4O0 p w inside
  · subst k
    have same : P113L2785S5O0.box = b := Option.some.inj (sourceP113L2785S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0025.rowP113L2785S5O0 p w inside
  · subst k
    have same : P113L2785S6O0.box = b := Option.some.inj (sourceP113L2785S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0025.rowP113L2785S6O0 p w inside
  · subst k
    have same : P113L2785S7O0.box = b := Option.some.inj (sourceP113L2785S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0025.rowP113L2785S7O0 p w inside
  · subst k
    have same : P113L2785S8O0.box = b := Option.some.inj (sourceP113L2785S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0025.rowP113L2785S8O0 p w inside
  · subst k
    have same : P113L2785S9O0.box = b := Option.some.inj (sourceP113L2785S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0025.rowP113L2785S9O0 p w inside
  · subst k
    have same : P113L2786S5O0.box = b := Option.some.inj (sourceP113L2786S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0025.rowP113L2786S5O0 p w inside
  · subst k
    have same : P113L2811S4O0.box = b := Option.some.inj (sourceP113L2811S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0025.rowP113L2811S4O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0113Block0025
