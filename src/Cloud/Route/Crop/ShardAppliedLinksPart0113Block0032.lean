import Cloud.Route.Crop.AppliedLinksPart0113Block0032
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0113Block0032
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((113,3689,1,0),P113L3689S1O0.box),((113,3690,4,0),P113L3690S4O0.box),((113,3690,7,0),P113L3690S7O0.box),((113,3691,0,0),P113L3691S0O0.box),((113,3691,1,0),P113L3691S1O0.box),((113,3691,3,0),P113L3691S3O0.box),((113,3691,5,0),P113L3691S5O0.box),((113,3691,6,0),P113L3691S6O0.box),((113,3699,0,0),P113L3699S0O0.box),((113,3699,1,0),P113L3699S1O0.box),((113,3699,2,0),P113L3699S2O0.box),((113,3713,2,0),P113L3713S2O0.box),((113,3721,3,0),P113L3721S3O0.box),((113,3726,1,0),P113L3726S1O0.box),((113,3731,3,0),P113L3731S3O0.box),((113,3731,5,0),P113L3731S5O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP113L3689S1O0 : source (113,3689,1,0) = some P113L3689S1O0.box := by decide +kernel
theorem sourceP113L3690S4O0 : source (113,3690,4,0) = some P113L3690S4O0.box := by decide +kernel
theorem sourceP113L3690S7O0 : source (113,3690,7,0) = some P113L3690S7O0.box := by decide +kernel
theorem sourceP113L3691S0O0 : source (113,3691,0,0) = some P113L3691S0O0.box := by decide +kernel
theorem sourceP113L3691S1O0 : source (113,3691,1,0) = some P113L3691S1O0.box := by decide +kernel
theorem sourceP113L3691S3O0 : source (113,3691,3,0) = some P113L3691S3O0.box := by decide +kernel
theorem sourceP113L3691S5O0 : source (113,3691,5,0) = some P113L3691S5O0.box := by decide +kernel
theorem sourceP113L3691S6O0 : source (113,3691,6,0) = some P113L3691S6O0.box := by decide +kernel
theorem sourceP113L3699S0O0 : source (113,3699,0,0) = some P113L3699S0O0.box := by decide +kernel
theorem sourceP113L3699S1O0 : source (113,3699,1,0) = some P113L3699S1O0.box := by decide +kernel
theorem sourceP113L3699S2O0 : source (113,3699,2,0) = some P113L3699S2O0.box := by decide +kernel
theorem sourceP113L3713S2O0 : source (113,3713,2,0) = some P113L3713S2O0.box := by decide +kernel
theorem sourceP113L3721S3O0 : source (113,3721,3,0) = some P113L3721S3O0.box := by decide +kernel
theorem sourceP113L3726S1O0 : source (113,3726,1,0) = some P113L3726S1O0.box := by decide +kernel
theorem sourceP113L3731S3O0 : source (113,3731,3,0) = some P113L3731S3O0.box := by decide +kernel
theorem sourceP113L3731S5O0 : source (113,3731,5,0) = some P113L3731S5O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (113,3689,1,0) ∨ k = (113,3690,4,0) ∨ k = (113,3690,7,0) ∨ k = (113,3691,0,0) ∨ k = (113,3691,1,0) ∨ k = (113,3691,3,0) ∨ k = (113,3691,5,0) ∨ k = (113,3691,6,0) ∨ k = (113,3699,0,0) ∨ k = (113,3699,1,0) ∨ k = (113,3699,2,0) ∨ k = (113,3713,2,0) ∨ k = (113,3721,3,0) ∨ k = (113,3726,1,0) ∨ k = (113,3731,3,0) ∨ k = (113,3731,5,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0113.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P113L3689S1O0.box = b := Option.some.inj (sourceP113L3689S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0032.rowP113L3689S1O0 p w inside
  · subst k
    have same : P113L3690S4O0.box = b := Option.some.inj (sourceP113L3690S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0032.rowP113L3690S4O0 p w inside
  · subst k
    have same : P113L3690S7O0.box = b := Option.some.inj (sourceP113L3690S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0032.rowP113L3690S7O0 p w inside
  · subst k
    have same : P113L3691S0O0.box = b := Option.some.inj (sourceP113L3691S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0032.rowP113L3691S0O0 p w inside
  · subst k
    have same : P113L3691S1O0.box = b := Option.some.inj (sourceP113L3691S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0032.rowP113L3691S1O0 p w inside
  · subst k
    have same : P113L3691S3O0.box = b := Option.some.inj (sourceP113L3691S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0032.rowP113L3691S3O0 p w inside
  · subst k
    have same : P113L3691S5O0.box = b := Option.some.inj (sourceP113L3691S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0032.rowP113L3691S5O0 p w inside
  · subst k
    have same : P113L3691S6O0.box = b := Option.some.inj (sourceP113L3691S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0032.rowP113L3691S6O0 p w inside
  · subst k
    have same : P113L3699S0O0.box = b := Option.some.inj (sourceP113L3699S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0032.rowP113L3699S0O0 p w inside
  · subst k
    have same : P113L3699S1O0.box = b := Option.some.inj (sourceP113L3699S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0032.rowP113L3699S1O0 p w inside
  · subst k
    have same : P113L3699S2O0.box = b := Option.some.inj (sourceP113L3699S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0032.rowP113L3699S2O0 p w inside
  · subst k
    have same : P113L3713S2O0.box = b := Option.some.inj (sourceP113L3713S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0032.rowP113L3713S2O0 p w inside
  · subst k
    have same : P113L3721S3O0.box = b := Option.some.inj (sourceP113L3721S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0032.rowP113L3721S3O0 p w inside
  · subst k
    have same : P113L3726S1O0.box = b := Option.some.inj (sourceP113L3726S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0032.rowP113L3726S1O0 p w inside
  · subst k
    have same : P113L3731S3O0.box = b := Option.some.inj (sourceP113L3731S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0032.rowP113L3731S3O0 p w inside
  · subst k
    have same : P113L3731S5O0.box = b := Option.some.inj (sourceP113L3731S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0032.rowP113L3731S5O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0113Block0032
