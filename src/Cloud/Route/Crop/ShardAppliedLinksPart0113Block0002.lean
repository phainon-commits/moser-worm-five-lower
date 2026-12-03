import Cloud.Route.Crop.AppliedLinksPart0113Block0002
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0113Block0002
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((113,89,0,0),P113L89S0O0.box),((113,89,1,0),P113L89S1O0.box),((113,135,3,0),P113L135S3O0.box),((113,151,0,0),P113L151S0O0.box),((113,151,1,0),P113L151S1O0.box),((113,151,2,0),P113L151S2O0.box),((113,151,3,0),P113L151S3O0.box),((113,151,10,0),P113L151S10O0.box),((113,151,12,0),P113L151S12O0.box),((113,151,13,0),P113L151S13O0.box),((113,153,0,0),P113L153S0O0.box),((113,155,1,0),P113L155S1O0.box),((113,155,2,0),P113L155S2O0.box),((113,155,3,0),P113L155S3O0.box),((113,155,4,0),P113L155S4O0.box),((113,155,5,0),P113L155S5O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP113L89S0O0 : source (113,89,0,0) = some P113L89S0O0.box := by decide +kernel
theorem sourceP113L89S1O0 : source (113,89,1,0) = some P113L89S1O0.box := by decide +kernel
theorem sourceP113L135S3O0 : source (113,135,3,0) = some P113L135S3O0.box := by decide +kernel
theorem sourceP113L151S0O0 : source (113,151,0,0) = some P113L151S0O0.box := by decide +kernel
theorem sourceP113L151S1O0 : source (113,151,1,0) = some P113L151S1O0.box := by decide +kernel
theorem sourceP113L151S2O0 : source (113,151,2,0) = some P113L151S2O0.box := by decide +kernel
theorem sourceP113L151S3O0 : source (113,151,3,0) = some P113L151S3O0.box := by decide +kernel
theorem sourceP113L151S10O0 : source (113,151,10,0) = some P113L151S10O0.box := by decide +kernel
theorem sourceP113L151S12O0 : source (113,151,12,0) = some P113L151S12O0.box := by decide +kernel
theorem sourceP113L151S13O0 : source (113,151,13,0) = some P113L151S13O0.box := by decide +kernel
theorem sourceP113L153S0O0 : source (113,153,0,0) = some P113L153S0O0.box := by decide +kernel
theorem sourceP113L155S1O0 : source (113,155,1,0) = some P113L155S1O0.box := by decide +kernel
theorem sourceP113L155S2O0 : source (113,155,2,0) = some P113L155S2O0.box := by decide +kernel
theorem sourceP113L155S3O0 : source (113,155,3,0) = some P113L155S3O0.box := by decide +kernel
theorem sourceP113L155S4O0 : source (113,155,4,0) = some P113L155S4O0.box := by decide +kernel
theorem sourceP113L155S5O0 : source (113,155,5,0) = some P113L155S5O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (113,89,0,0) ∨ k = (113,89,1,0) ∨ k = (113,135,3,0) ∨ k = (113,151,0,0) ∨ k = (113,151,1,0) ∨ k = (113,151,2,0) ∨ k = (113,151,3,0) ∨ k = (113,151,10,0) ∨ k = (113,151,12,0) ∨ k = (113,151,13,0) ∨ k = (113,153,0,0) ∨ k = (113,155,1,0) ∨ k = (113,155,2,0) ∨ k = (113,155,3,0) ∨ k = (113,155,4,0) ∨ k = (113,155,5,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0113.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P113L89S0O0.box = b := Option.some.inj (sourceP113L89S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0002.rowP113L89S0O0 p w inside
  · subst k
    have same : P113L89S1O0.box = b := Option.some.inj (sourceP113L89S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0002.rowP113L89S1O0 p w inside
  · subst k
    have same : P113L135S3O0.box = b := Option.some.inj (sourceP113L135S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0002.rowP113L135S3O0 p w inside
  · subst k
    have same : P113L151S0O0.box = b := Option.some.inj (sourceP113L151S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0002.rowP113L151S0O0 p w inside
  · subst k
    have same : P113L151S1O0.box = b := Option.some.inj (sourceP113L151S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0002.rowP113L151S1O0 p w inside
  · subst k
    have same : P113L151S2O0.box = b := Option.some.inj (sourceP113L151S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0002.rowP113L151S2O0 p w inside
  · subst k
    have same : P113L151S3O0.box = b := Option.some.inj (sourceP113L151S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0002.rowP113L151S3O0 p w inside
  · subst k
    have same : P113L151S10O0.box = b := Option.some.inj (sourceP113L151S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0002.rowP113L151S10O0 p w inside
  · subst k
    have same : P113L151S12O0.box = b := Option.some.inj (sourceP113L151S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0002.rowP113L151S12O0 p w inside
  · subst k
    have same : P113L151S13O0.box = b := Option.some.inj (sourceP113L151S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0002.rowP113L151S13O0 p w inside
  · subst k
    have same : P113L153S0O0.box = b := Option.some.inj (sourceP113L153S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0002.rowP113L153S0O0 p w inside
  · subst k
    have same : P113L155S1O0.box = b := Option.some.inj (sourceP113L155S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0002.rowP113L155S1O0 p w inside
  · subst k
    have same : P113L155S2O0.box = b := Option.some.inj (sourceP113L155S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0002.rowP113L155S2O0 p w inside
  · subst k
    have same : P113L155S3O0.box = b := Option.some.inj (sourceP113L155S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0002.rowP113L155S3O0 p w inside
  · subst k
    have same : P113L155S4O0.box = b := Option.some.inj (sourceP113L155S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0002.rowP113L155S4O0 p w inside
  · subst k
    have same : P113L155S5O0.box = b := Option.some.inj (sourceP113L155S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0002.rowP113L155S5O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0113Block0002
