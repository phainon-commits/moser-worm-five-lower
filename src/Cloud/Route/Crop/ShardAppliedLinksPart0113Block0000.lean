import Cloud.Route.Crop.AppliedLinksPart0113Block0000
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0113Block0000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((113,23,0,0),P113L23S0O0.box),((113,23,1,0),P113L23S1O0.box),((113,23,2,0),P113L23S2O0.box),((113,23,3,0),P113L23S3O0.box),((113,31,8,0),P113L31S8O0.box),((113,48,0,0),P113L48S0O0.box),((113,48,2,0),P113L48S2O0.box),((113,48,4,0),P113L48S4O0.box),((113,48,5,0),P113L48S5O0.box),((113,48,6,0),P113L48S6O0.box),((113,48,12,0),P113L48S12O0.box),((113,48,13,0),P113L48S13O0.box),((113,56,0,0),P113L56S0O0.box),((113,56,1,0),P113L56S1O0.box),((113,56,3,0),P113L56S3O0.box),((113,56,7,0),P113L56S7O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP113L23S0O0 : source (113,23,0,0) = some P113L23S0O0.box := by decide +kernel
theorem sourceP113L23S1O0 : source (113,23,1,0) = some P113L23S1O0.box := by decide +kernel
theorem sourceP113L23S2O0 : source (113,23,2,0) = some P113L23S2O0.box := by decide +kernel
theorem sourceP113L23S3O0 : source (113,23,3,0) = some P113L23S3O0.box := by decide +kernel
theorem sourceP113L31S8O0 : source (113,31,8,0) = some P113L31S8O0.box := by decide +kernel
theorem sourceP113L48S0O0 : source (113,48,0,0) = some P113L48S0O0.box := by decide +kernel
theorem sourceP113L48S2O0 : source (113,48,2,0) = some P113L48S2O0.box := by decide +kernel
theorem sourceP113L48S4O0 : source (113,48,4,0) = some P113L48S4O0.box := by decide +kernel
theorem sourceP113L48S5O0 : source (113,48,5,0) = some P113L48S5O0.box := by decide +kernel
theorem sourceP113L48S6O0 : source (113,48,6,0) = some P113L48S6O0.box := by decide +kernel
theorem sourceP113L48S12O0 : source (113,48,12,0) = some P113L48S12O0.box := by decide +kernel
theorem sourceP113L48S13O0 : source (113,48,13,0) = some P113L48S13O0.box := by decide +kernel
theorem sourceP113L56S0O0 : source (113,56,0,0) = some P113L56S0O0.box := by decide +kernel
theorem sourceP113L56S1O0 : source (113,56,1,0) = some P113L56S1O0.box := by decide +kernel
theorem sourceP113L56S3O0 : source (113,56,3,0) = some P113L56S3O0.box := by decide +kernel
theorem sourceP113L56S7O0 : source (113,56,7,0) = some P113L56S7O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (113,23,0,0) ∨ k = (113,23,1,0) ∨ k = (113,23,2,0) ∨ k = (113,23,3,0) ∨ k = (113,31,8,0) ∨ k = (113,48,0,0) ∨ k = (113,48,2,0) ∨ k = (113,48,4,0) ∨ k = (113,48,5,0) ∨ k = (113,48,6,0) ∨ k = (113,48,12,0) ∨ k = (113,48,13,0) ∨ k = (113,56,0,0) ∨ k = (113,56,1,0) ∨ k = (113,56,3,0) ∨ k = (113,56,7,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0113.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P113L23S0O0.box = b := Option.some.inj (sourceP113L23S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0000.rowP113L23S0O0 p w inside
  · subst k
    have same : P113L23S1O0.box = b := Option.some.inj (sourceP113L23S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0000.rowP113L23S1O0 p w inside
  · subst k
    have same : P113L23S2O0.box = b := Option.some.inj (sourceP113L23S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0000.rowP113L23S2O0 p w inside
  · subst k
    have same : P113L23S3O0.box = b := Option.some.inj (sourceP113L23S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0000.rowP113L23S3O0 p w inside
  · subst k
    have same : P113L31S8O0.box = b := Option.some.inj (sourceP113L31S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0000.rowP113L31S8O0 p w inside
  · subst k
    have same : P113L48S0O0.box = b := Option.some.inj (sourceP113L48S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0000.rowP113L48S0O0 p w inside
  · subst k
    have same : P113L48S2O0.box = b := Option.some.inj (sourceP113L48S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0000.rowP113L48S2O0 p w inside
  · subst k
    have same : P113L48S4O0.box = b := Option.some.inj (sourceP113L48S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0000.rowP113L48S4O0 p w inside
  · subst k
    have same : P113L48S5O0.box = b := Option.some.inj (sourceP113L48S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0000.rowP113L48S5O0 p w inside
  · subst k
    have same : P113L48S6O0.box = b := Option.some.inj (sourceP113L48S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0000.rowP113L48S6O0 p w inside
  · subst k
    have same : P113L48S12O0.box = b := Option.some.inj (sourceP113L48S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0000.rowP113L48S12O0 p w inside
  · subst k
    have same : P113L48S13O0.box = b := Option.some.inj (sourceP113L48S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0000.rowP113L48S13O0 p w inside
  · subst k
    have same : P113L56S0O0.box = b := Option.some.inj (sourceP113L56S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0000.rowP113L56S0O0 p w inside
  · subst k
    have same : P113L56S1O0.box = b := Option.some.inj (sourceP113L56S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0000.rowP113L56S1O0 p w inside
  · subst k
    have same : P113L56S3O0.box = b := Option.some.inj (sourceP113L56S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0000.rowP113L56S3O0 p w inside
  · subst k
    have same : P113L56S7O0.box = b := Option.some.inj (sourceP113L56S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0000.rowP113L56S7O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0113Block0000
