import Cloud.Route.Crop.AppliedLinksPart0113Block0044
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0113Block0044
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((113,5723,6,0),P113L5723S6O0.box),((113,5723,7,0),P113L5723S7O0.box),((113,5729,0,0),P113L5729S0O0.box),((113,5729,2,0),P113L5729S2O0.box),((113,5736,0,0),P113L5736S0O0.box),((113,5741,0,0),P113L5741S0O0.box),((113,5743,0,0),P113L5743S0O0.box),((113,5752,1,0),P113L5752S1O0.box),((113,5763,1,0),P113L5763S1O0.box),((113,5766,5,0),P113L5766S5O0.box),((113,5766,6,0),P113L5766S6O0.box),((113,5799,0,0),P113L5799S0O0.box),((113,5799,1,0),P113L5799S1O0.box),((113,5821,0,0),P113L5821S0O0.box),((113,5840,0,0),P113L5840S0O0.box),((113,5926,0,0),P113L5926S0O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP113L5723S6O0 : source (113,5723,6,0) = some P113L5723S6O0.box := by decide +kernel
theorem sourceP113L5723S7O0 : source (113,5723,7,0) = some P113L5723S7O0.box := by decide +kernel
theorem sourceP113L5729S0O0 : source (113,5729,0,0) = some P113L5729S0O0.box := by decide +kernel
theorem sourceP113L5729S2O0 : source (113,5729,2,0) = some P113L5729S2O0.box := by decide +kernel
theorem sourceP113L5736S0O0 : source (113,5736,0,0) = some P113L5736S0O0.box := by decide +kernel
theorem sourceP113L5741S0O0 : source (113,5741,0,0) = some P113L5741S0O0.box := by decide +kernel
theorem sourceP113L5743S0O0 : source (113,5743,0,0) = some P113L5743S0O0.box := by decide +kernel
theorem sourceP113L5752S1O0 : source (113,5752,1,0) = some P113L5752S1O0.box := by decide +kernel
theorem sourceP113L5763S1O0 : source (113,5763,1,0) = some P113L5763S1O0.box := by decide +kernel
theorem sourceP113L5766S5O0 : source (113,5766,5,0) = some P113L5766S5O0.box := by decide +kernel
theorem sourceP113L5766S6O0 : source (113,5766,6,0) = some P113L5766S6O0.box := by decide +kernel
theorem sourceP113L5799S0O0 : source (113,5799,0,0) = some P113L5799S0O0.box := by decide +kernel
theorem sourceP113L5799S1O0 : source (113,5799,1,0) = some P113L5799S1O0.box := by decide +kernel
theorem sourceP113L5821S0O0 : source (113,5821,0,0) = some P113L5821S0O0.box := by decide +kernel
theorem sourceP113L5840S0O0 : source (113,5840,0,0) = some P113L5840S0O0.box := by decide +kernel
theorem sourceP113L5926S0O0 : source (113,5926,0,0) = some P113L5926S0O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (113,5723,6,0) ∨ k = (113,5723,7,0) ∨ k = (113,5729,0,0) ∨ k = (113,5729,2,0) ∨ k = (113,5736,0,0) ∨ k = (113,5741,0,0) ∨ k = (113,5743,0,0) ∨ k = (113,5752,1,0) ∨ k = (113,5763,1,0) ∨ k = (113,5766,5,0) ∨ k = (113,5766,6,0) ∨ k = (113,5799,0,0) ∨ k = (113,5799,1,0) ∨ k = (113,5821,0,0) ∨ k = (113,5840,0,0) ∨ k = (113,5926,0,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0113.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P113L5723S6O0.box = b := Option.some.inj (sourceP113L5723S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0044.rowP113L5723S6O0 p w inside
  · subst k
    have same : P113L5723S7O0.box = b := Option.some.inj (sourceP113L5723S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0044.rowP113L5723S7O0 p w inside
  · subst k
    have same : P113L5729S0O0.box = b := Option.some.inj (sourceP113L5729S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0044.rowP113L5729S0O0 p w inside
  · subst k
    have same : P113L5729S2O0.box = b := Option.some.inj (sourceP113L5729S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0044.rowP113L5729S2O0 p w inside
  · subst k
    have same : P113L5736S0O0.box = b := Option.some.inj (sourceP113L5736S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0044.rowP113L5736S0O0 p w inside
  · subst k
    have same : P113L5741S0O0.box = b := Option.some.inj (sourceP113L5741S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0044.rowP113L5741S0O0 p w inside
  · subst k
    have same : P113L5743S0O0.box = b := Option.some.inj (sourceP113L5743S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0044.rowP113L5743S0O0 p w inside
  · subst k
    have same : P113L5752S1O0.box = b := Option.some.inj (sourceP113L5752S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0044.rowP113L5752S1O0 p w inside
  · subst k
    have same : P113L5763S1O0.box = b := Option.some.inj (sourceP113L5763S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0044.rowP113L5763S1O0 p w inside
  · subst k
    have same : P113L5766S5O0.box = b := Option.some.inj (sourceP113L5766S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0044.rowP113L5766S5O0 p w inside
  · subst k
    have same : P113L5766S6O0.box = b := Option.some.inj (sourceP113L5766S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0044.rowP113L5766S6O0 p w inside
  · subst k
    have same : P113L5799S0O0.box = b := Option.some.inj (sourceP113L5799S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0044.rowP113L5799S0O0 p w inside
  · subst k
    have same : P113L5799S1O0.box = b := Option.some.inj (sourceP113L5799S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0044.rowP113L5799S1O0 p w inside
  · subst k
    have same : P113L5821S0O0.box = b := Option.some.inj (sourceP113L5821S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0044.rowP113L5821S0O0 p w inside
  · subst k
    have same : P113L5840S0O0.box = b := Option.some.inj (sourceP113L5840S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0044.rowP113L5840S0O0 p w inside
  · subst k
    have same : P113L5926S0O0.box = b := Option.some.inj (sourceP113L5926S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0044.rowP113L5926S0O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0113Block0044
