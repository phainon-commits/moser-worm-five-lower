import Cloud.Route.Crop.AppliedLinksPart0113Block0043
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0113Block0043
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((113,5522,2,0),P113L5522S2O0.box),((113,5525,0,0),P113L5525S0O0.box),((113,5530,0,0),P113L5530S0O0.box),((113,5530,1,0),P113L5530S1O0.box),((113,5530,2,0),P113L5530S2O0.box),((113,5530,3,0),P113L5530S3O0.box),((113,5530,4,0),P113L5530S4O0.box),((113,5530,5,0),P113L5530S5O0.box),((113,5530,6,0),P113L5530S6O0.box),((113,5530,7,0),P113L5530S7O0.box),((113,5530,8,0),P113L5530S8O0.box),((113,5530,9,0),P113L5530S9O0.box),((113,5530,10,0),P113L5530S10O0.box),((113,5550,1,0),P113L5550S1O0.box),((113,5723,0,0),P113L5723S0O0.box),((113,5723,5,0),P113L5723S5O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP113L5522S2O0 : source (113,5522,2,0) = some P113L5522S2O0.box := by decide +kernel
theorem sourceP113L5525S0O0 : source (113,5525,0,0) = some P113L5525S0O0.box := by decide +kernel
theorem sourceP113L5530S0O0 : source (113,5530,0,0) = some P113L5530S0O0.box := by decide +kernel
theorem sourceP113L5530S1O0 : source (113,5530,1,0) = some P113L5530S1O0.box := by decide +kernel
theorem sourceP113L5530S2O0 : source (113,5530,2,0) = some P113L5530S2O0.box := by decide +kernel
theorem sourceP113L5530S3O0 : source (113,5530,3,0) = some P113L5530S3O0.box := by decide +kernel
theorem sourceP113L5530S4O0 : source (113,5530,4,0) = some P113L5530S4O0.box := by decide +kernel
theorem sourceP113L5530S5O0 : source (113,5530,5,0) = some P113L5530S5O0.box := by decide +kernel
theorem sourceP113L5530S6O0 : source (113,5530,6,0) = some P113L5530S6O0.box := by decide +kernel
theorem sourceP113L5530S7O0 : source (113,5530,7,0) = some P113L5530S7O0.box := by decide +kernel
theorem sourceP113L5530S8O0 : source (113,5530,8,0) = some P113L5530S8O0.box := by decide +kernel
theorem sourceP113L5530S9O0 : source (113,5530,9,0) = some P113L5530S9O0.box := by decide +kernel
theorem sourceP113L5530S10O0 : source (113,5530,10,0) = some P113L5530S10O0.box := by decide +kernel
theorem sourceP113L5550S1O0 : source (113,5550,1,0) = some P113L5550S1O0.box := by decide +kernel
theorem sourceP113L5723S0O0 : source (113,5723,0,0) = some P113L5723S0O0.box := by decide +kernel
theorem sourceP113L5723S5O0 : source (113,5723,5,0) = some P113L5723S5O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (113,5522,2,0) ∨ k = (113,5525,0,0) ∨ k = (113,5530,0,0) ∨ k = (113,5530,1,0) ∨ k = (113,5530,2,0) ∨ k = (113,5530,3,0) ∨ k = (113,5530,4,0) ∨ k = (113,5530,5,0) ∨ k = (113,5530,6,0) ∨ k = (113,5530,7,0) ∨ k = (113,5530,8,0) ∨ k = (113,5530,9,0) ∨ k = (113,5530,10,0) ∨ k = (113,5550,1,0) ∨ k = (113,5723,0,0) ∨ k = (113,5723,5,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0113.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P113L5522S2O0.box = b := Option.some.inj (sourceP113L5522S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0043.rowP113L5522S2O0 p w inside
  · subst k
    have same : P113L5525S0O0.box = b := Option.some.inj (sourceP113L5525S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0043.rowP113L5525S0O0 p w inside
  · subst k
    have same : P113L5530S0O0.box = b := Option.some.inj (sourceP113L5530S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0043.rowP113L5530S0O0 p w inside
  · subst k
    have same : P113L5530S1O0.box = b := Option.some.inj (sourceP113L5530S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0043.rowP113L5530S1O0 p w inside
  · subst k
    have same : P113L5530S2O0.box = b := Option.some.inj (sourceP113L5530S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0043.rowP113L5530S2O0 p w inside
  · subst k
    have same : P113L5530S3O0.box = b := Option.some.inj (sourceP113L5530S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0043.rowP113L5530S3O0 p w inside
  · subst k
    have same : P113L5530S4O0.box = b := Option.some.inj (sourceP113L5530S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0043.rowP113L5530S4O0 p w inside
  · subst k
    have same : P113L5530S5O0.box = b := Option.some.inj (sourceP113L5530S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0043.rowP113L5530S5O0 p w inside
  · subst k
    have same : P113L5530S6O0.box = b := Option.some.inj (sourceP113L5530S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0043.rowP113L5530S6O0 p w inside
  · subst k
    have same : P113L5530S7O0.box = b := Option.some.inj (sourceP113L5530S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0043.rowP113L5530S7O0 p w inside
  · subst k
    have same : P113L5530S8O0.box = b := Option.some.inj (sourceP113L5530S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0043.rowP113L5530S8O0 p w inside
  · subst k
    have same : P113L5530S9O0.box = b := Option.some.inj (sourceP113L5530S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0043.rowP113L5530S9O0 p w inside
  · subst k
    have same : P113L5530S10O0.box = b := Option.some.inj (sourceP113L5530S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0043.rowP113L5530S10O0 p w inside
  · subst k
    have same : P113L5550S1O0.box = b := Option.some.inj (sourceP113L5550S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0043.rowP113L5550S1O0 p w inside
  · subst k
    have same : P113L5723S0O0.box = b := Option.some.inj (sourceP113L5723S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0043.rowP113L5723S0O0 p w inside
  · subst k
    have same : P113L5723S5O0.box = b := Option.some.inj (sourceP113L5723S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0043.rowP113L5723S5O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0113Block0043
