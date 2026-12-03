import Cloud.Route.Crop.AppliedLinksPart0113Block0036
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0113Block0036
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((113,3914,9,0),P113L3914S9O0.box),((113,3914,10,0),P113L3914S10O0.box),((113,3924,0,0),P113L3924S0O0.box),((113,3924,1,0),P113L3924S1O0.box),((113,3924,2,0),P113L3924S2O0.box),((113,3925,1,0),P113L3925S1O0.box),((113,3925,2,0),P113L3925S2O0.box),((113,3925,3,0),P113L3925S3O0.box),((113,3951,0,0),P113L3951S0O0.box),((113,3976,1,0),P113L3976S1O0.box),((113,3976,2,0),P113L3976S2O0.box),((113,3976,5,0),P113L3976S5O0.box),((113,3976,6,0),P113L3976S6O0.box),((113,3978,1,0),P113L3978S1O0.box),((113,3978,3,0),P113L3978S3O0.box),((113,3982,2,0),P113L3982S2O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP113L3914S9O0 : source (113,3914,9,0) = some P113L3914S9O0.box := by decide +kernel
theorem sourceP113L3914S10O0 : source (113,3914,10,0) = some P113L3914S10O0.box := by decide +kernel
theorem sourceP113L3924S0O0 : source (113,3924,0,0) = some P113L3924S0O0.box := by decide +kernel
theorem sourceP113L3924S1O0 : source (113,3924,1,0) = some P113L3924S1O0.box := by decide +kernel
theorem sourceP113L3924S2O0 : source (113,3924,2,0) = some P113L3924S2O0.box := by decide +kernel
theorem sourceP113L3925S1O0 : source (113,3925,1,0) = some P113L3925S1O0.box := by decide +kernel
theorem sourceP113L3925S2O0 : source (113,3925,2,0) = some P113L3925S2O0.box := by decide +kernel
theorem sourceP113L3925S3O0 : source (113,3925,3,0) = some P113L3925S3O0.box := by decide +kernel
theorem sourceP113L3951S0O0 : source (113,3951,0,0) = some P113L3951S0O0.box := by decide +kernel
theorem sourceP113L3976S1O0 : source (113,3976,1,0) = some P113L3976S1O0.box := by decide +kernel
theorem sourceP113L3976S2O0 : source (113,3976,2,0) = some P113L3976S2O0.box := by decide +kernel
theorem sourceP113L3976S5O0 : source (113,3976,5,0) = some P113L3976S5O0.box := by decide +kernel
theorem sourceP113L3976S6O0 : source (113,3976,6,0) = some P113L3976S6O0.box := by decide +kernel
theorem sourceP113L3978S1O0 : source (113,3978,1,0) = some P113L3978S1O0.box := by decide +kernel
theorem sourceP113L3978S3O0 : source (113,3978,3,0) = some P113L3978S3O0.box := by decide +kernel
theorem sourceP113L3982S2O0 : source (113,3982,2,0) = some P113L3982S2O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (113,3914,9,0) ∨ k = (113,3914,10,0) ∨ k = (113,3924,0,0) ∨ k = (113,3924,1,0) ∨ k = (113,3924,2,0) ∨ k = (113,3925,1,0) ∨ k = (113,3925,2,0) ∨ k = (113,3925,3,0) ∨ k = (113,3951,0,0) ∨ k = (113,3976,1,0) ∨ k = (113,3976,2,0) ∨ k = (113,3976,5,0) ∨ k = (113,3976,6,0) ∨ k = (113,3978,1,0) ∨ k = (113,3978,3,0) ∨ k = (113,3982,2,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0113.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P113L3914S9O0.box = b := Option.some.inj (sourceP113L3914S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0036.rowP113L3914S9O0 p w inside
  · subst k
    have same : P113L3914S10O0.box = b := Option.some.inj (sourceP113L3914S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0036.rowP113L3914S10O0 p w inside
  · subst k
    have same : P113L3924S0O0.box = b := Option.some.inj (sourceP113L3924S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0036.rowP113L3924S0O0 p w inside
  · subst k
    have same : P113L3924S1O0.box = b := Option.some.inj (sourceP113L3924S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0036.rowP113L3924S1O0 p w inside
  · subst k
    have same : P113L3924S2O0.box = b := Option.some.inj (sourceP113L3924S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0036.rowP113L3924S2O0 p w inside
  · subst k
    have same : P113L3925S1O0.box = b := Option.some.inj (sourceP113L3925S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0036.rowP113L3925S1O0 p w inside
  · subst k
    have same : P113L3925S2O0.box = b := Option.some.inj (sourceP113L3925S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0036.rowP113L3925S2O0 p w inside
  · subst k
    have same : P113L3925S3O0.box = b := Option.some.inj (sourceP113L3925S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0036.rowP113L3925S3O0 p w inside
  · subst k
    have same : P113L3951S0O0.box = b := Option.some.inj (sourceP113L3951S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0036.rowP113L3951S0O0 p w inside
  · subst k
    have same : P113L3976S1O0.box = b := Option.some.inj (sourceP113L3976S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0036.rowP113L3976S1O0 p w inside
  · subst k
    have same : P113L3976S2O0.box = b := Option.some.inj (sourceP113L3976S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0036.rowP113L3976S2O0 p w inside
  · subst k
    have same : P113L3976S5O0.box = b := Option.some.inj (sourceP113L3976S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0036.rowP113L3976S5O0 p w inside
  · subst k
    have same : P113L3976S6O0.box = b := Option.some.inj (sourceP113L3976S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0036.rowP113L3976S6O0 p w inside
  · subst k
    have same : P113L3978S1O0.box = b := Option.some.inj (sourceP113L3978S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0036.rowP113L3978S1O0 p w inside
  · subst k
    have same : P113L3978S3O0.box = b := Option.some.inj (sourceP113L3978S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0036.rowP113L3978S3O0 p w inside
  · subst k
    have same : P113L3982S2O0.box = b := Option.some.inj (sourceP113L3982S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0036.rowP113L3982S2O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0113Block0036
