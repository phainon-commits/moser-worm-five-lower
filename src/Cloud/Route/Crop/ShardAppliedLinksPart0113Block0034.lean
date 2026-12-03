import Cloud.Route.Crop.AppliedLinksPart0113Block0034
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0113Block0034
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((113,3760,0,0),P113L3760S0O0.box),((113,3760,1,0),P113L3760S1O0.box),((113,3760,5,0),P113L3760S5O0.box),((113,3760,9,0),P113L3760S9O0.box),((113,3760,13,0),P113L3760S13O0.box),((113,3761,0,0),P113L3761S0O0.box),((113,3761,11,0),P113L3761S11O0.box),((113,3785,0,0),P113L3785S0O0.box),((113,3790,0,0),P113L3790S0O0.box),((113,3815,0,0),P113L3815S0O0.box),((113,3817,2,0),P113L3817S2O0.box),((113,3825,8,0),P113L3825S8O0.box),((113,3832,0,0),P113L3832S0O0.box),((113,3841,2,0),P113L3841S2O0.box),((113,3841,6,0),P113L3841S6O0.box),((113,3855,0,0),P113L3855S0O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP113L3760S0O0 : source (113,3760,0,0) = some P113L3760S0O0.box := by decide +kernel
theorem sourceP113L3760S1O0 : source (113,3760,1,0) = some P113L3760S1O0.box := by decide +kernel
theorem sourceP113L3760S5O0 : source (113,3760,5,0) = some P113L3760S5O0.box := by decide +kernel
theorem sourceP113L3760S9O0 : source (113,3760,9,0) = some P113L3760S9O0.box := by decide +kernel
theorem sourceP113L3760S13O0 : source (113,3760,13,0) = some P113L3760S13O0.box := by decide +kernel
theorem sourceP113L3761S0O0 : source (113,3761,0,0) = some P113L3761S0O0.box := by decide +kernel
theorem sourceP113L3761S11O0 : source (113,3761,11,0) = some P113L3761S11O0.box := by decide +kernel
theorem sourceP113L3785S0O0 : source (113,3785,0,0) = some P113L3785S0O0.box := by decide +kernel
theorem sourceP113L3790S0O0 : source (113,3790,0,0) = some P113L3790S0O0.box := by decide +kernel
theorem sourceP113L3815S0O0 : source (113,3815,0,0) = some P113L3815S0O0.box := by decide +kernel
theorem sourceP113L3817S2O0 : source (113,3817,2,0) = some P113L3817S2O0.box := by decide +kernel
theorem sourceP113L3825S8O0 : source (113,3825,8,0) = some P113L3825S8O0.box := by decide +kernel
theorem sourceP113L3832S0O0 : source (113,3832,0,0) = some P113L3832S0O0.box := by decide +kernel
theorem sourceP113L3841S2O0 : source (113,3841,2,0) = some P113L3841S2O0.box := by decide +kernel
theorem sourceP113L3841S6O0 : source (113,3841,6,0) = some P113L3841S6O0.box := by decide +kernel
theorem sourceP113L3855S0O0 : source (113,3855,0,0) = some P113L3855S0O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (113,3760,0,0) ∨ k = (113,3760,1,0) ∨ k = (113,3760,5,0) ∨ k = (113,3760,9,0) ∨ k = (113,3760,13,0) ∨ k = (113,3761,0,0) ∨ k = (113,3761,11,0) ∨ k = (113,3785,0,0) ∨ k = (113,3790,0,0) ∨ k = (113,3815,0,0) ∨ k = (113,3817,2,0) ∨ k = (113,3825,8,0) ∨ k = (113,3832,0,0) ∨ k = (113,3841,2,0) ∨ k = (113,3841,6,0) ∨ k = (113,3855,0,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0113.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P113L3760S0O0.box = b := Option.some.inj (sourceP113L3760S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0034.rowP113L3760S0O0 p w inside
  · subst k
    have same : P113L3760S1O0.box = b := Option.some.inj (sourceP113L3760S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0034.rowP113L3760S1O0 p w inside
  · subst k
    have same : P113L3760S5O0.box = b := Option.some.inj (sourceP113L3760S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0034.rowP113L3760S5O0 p w inside
  · subst k
    have same : P113L3760S9O0.box = b := Option.some.inj (sourceP113L3760S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0034.rowP113L3760S9O0 p w inside
  · subst k
    have same : P113L3760S13O0.box = b := Option.some.inj (sourceP113L3760S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0034.rowP113L3760S13O0 p w inside
  · subst k
    have same : P113L3761S0O0.box = b := Option.some.inj (sourceP113L3761S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0034.rowP113L3761S0O0 p w inside
  · subst k
    have same : P113L3761S11O0.box = b := Option.some.inj (sourceP113L3761S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0034.rowP113L3761S11O0 p w inside
  · subst k
    have same : P113L3785S0O0.box = b := Option.some.inj (sourceP113L3785S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0034.rowP113L3785S0O0 p w inside
  · subst k
    have same : P113L3790S0O0.box = b := Option.some.inj (sourceP113L3790S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0034.rowP113L3790S0O0 p w inside
  · subst k
    have same : P113L3815S0O0.box = b := Option.some.inj (sourceP113L3815S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0034.rowP113L3815S0O0 p w inside
  · subst k
    have same : P113L3817S2O0.box = b := Option.some.inj (sourceP113L3817S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0034.rowP113L3817S2O0 p w inside
  · subst k
    have same : P113L3825S8O0.box = b := Option.some.inj (sourceP113L3825S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0034.rowP113L3825S8O0 p w inside
  · subst k
    have same : P113L3832S0O0.box = b := Option.some.inj (sourceP113L3832S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0034.rowP113L3832S0O0 p w inside
  · subst k
    have same : P113L3841S2O0.box = b := Option.some.inj (sourceP113L3841S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0034.rowP113L3841S2O0 p w inside
  · subst k
    have same : P113L3841S6O0.box = b := Option.some.inj (sourceP113L3841S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0034.rowP113L3841S6O0 p w inside
  · subst k
    have same : P113L3855S0O0.box = b := Option.some.inj (sourceP113L3855S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0034.rowP113L3855S0O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0113Block0034
