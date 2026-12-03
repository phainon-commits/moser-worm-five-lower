import Cloud.Route.Crop.AppliedLinksPart0113Block0003
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0113Block0003
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((113,155,6,0),P113L155S6O0.box),((113,174,2,0),P113L174S2O0.box),((113,209,0,0),P113L209S0O0.box),((113,209,1,0),P113L209S1O0.box),((113,209,3,0),P113L209S3O0.box),((113,212,6,0),P113L212S6O0.box),((113,212,11,0),P113L212S11O0.box),((113,212,14,0),P113L212S14O0.box),((113,212,17,0),P113L212S17O0.box),((113,222,0,0),P113L222S0O0.box),((113,222,1,0),P113L222S1O0.box),((113,222,2,0),P113L222S2O0.box),((113,222,4,0),P113L222S4O0.box),((113,222,5,0),P113L222S5O0.box),((113,222,6,0),P113L222S6O0.box),((113,222,7,0),P113L222S7O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP113L155S6O0 : source (113,155,6,0) = some P113L155S6O0.box := by decide +kernel
theorem sourceP113L174S2O0 : source (113,174,2,0) = some P113L174S2O0.box := by decide +kernel
theorem sourceP113L209S0O0 : source (113,209,0,0) = some P113L209S0O0.box := by decide +kernel
theorem sourceP113L209S1O0 : source (113,209,1,0) = some P113L209S1O0.box := by decide +kernel
theorem sourceP113L209S3O0 : source (113,209,3,0) = some P113L209S3O0.box := by decide +kernel
theorem sourceP113L212S6O0 : source (113,212,6,0) = some P113L212S6O0.box := by decide +kernel
theorem sourceP113L212S11O0 : source (113,212,11,0) = some P113L212S11O0.box := by decide +kernel
theorem sourceP113L212S14O0 : source (113,212,14,0) = some P113L212S14O0.box := by decide +kernel
theorem sourceP113L212S17O0 : source (113,212,17,0) = some P113L212S17O0.box := by decide +kernel
theorem sourceP113L222S0O0 : source (113,222,0,0) = some P113L222S0O0.box := by decide +kernel
theorem sourceP113L222S1O0 : source (113,222,1,0) = some P113L222S1O0.box := by decide +kernel
theorem sourceP113L222S2O0 : source (113,222,2,0) = some P113L222S2O0.box := by decide +kernel
theorem sourceP113L222S4O0 : source (113,222,4,0) = some P113L222S4O0.box := by decide +kernel
theorem sourceP113L222S5O0 : source (113,222,5,0) = some P113L222S5O0.box := by decide +kernel
theorem sourceP113L222S6O0 : source (113,222,6,0) = some P113L222S6O0.box := by decide +kernel
theorem sourceP113L222S7O0 : source (113,222,7,0) = some P113L222S7O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (113,155,6,0) ∨ k = (113,174,2,0) ∨ k = (113,209,0,0) ∨ k = (113,209,1,0) ∨ k = (113,209,3,0) ∨ k = (113,212,6,0) ∨ k = (113,212,11,0) ∨ k = (113,212,14,0) ∨ k = (113,212,17,0) ∨ k = (113,222,0,0) ∨ k = (113,222,1,0) ∨ k = (113,222,2,0) ∨ k = (113,222,4,0) ∨ k = (113,222,5,0) ∨ k = (113,222,6,0) ∨ k = (113,222,7,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0113.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P113L155S6O0.box = b := Option.some.inj (sourceP113L155S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0003.rowP113L155S6O0 p w inside
  · subst k
    have same : P113L174S2O0.box = b := Option.some.inj (sourceP113L174S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0003.rowP113L174S2O0 p w inside
  · subst k
    have same : P113L209S0O0.box = b := Option.some.inj (sourceP113L209S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0003.rowP113L209S0O0 p w inside
  · subst k
    have same : P113L209S1O0.box = b := Option.some.inj (sourceP113L209S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0003.rowP113L209S1O0 p w inside
  · subst k
    have same : P113L209S3O0.box = b := Option.some.inj (sourceP113L209S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0003.rowP113L209S3O0 p w inside
  · subst k
    have same : P113L212S6O0.box = b := Option.some.inj (sourceP113L212S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0003.rowP113L212S6O0 p w inside
  · subst k
    have same : P113L212S11O0.box = b := Option.some.inj (sourceP113L212S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0003.rowP113L212S11O0 p w inside
  · subst k
    have same : P113L212S14O0.box = b := Option.some.inj (sourceP113L212S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0003.rowP113L212S14O0 p w inside
  · subst k
    have same : P113L212S17O0.box = b := Option.some.inj (sourceP113L212S17O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0003.rowP113L212S17O0 p w inside
  · subst k
    have same : P113L222S0O0.box = b := Option.some.inj (sourceP113L222S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0003.rowP113L222S0O0 p w inside
  · subst k
    have same : P113L222S1O0.box = b := Option.some.inj (sourceP113L222S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0003.rowP113L222S1O0 p w inside
  · subst k
    have same : P113L222S2O0.box = b := Option.some.inj (sourceP113L222S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0003.rowP113L222S2O0 p w inside
  · subst k
    have same : P113L222S4O0.box = b := Option.some.inj (sourceP113L222S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0003.rowP113L222S4O0 p w inside
  · subst k
    have same : P113L222S5O0.box = b := Option.some.inj (sourceP113L222S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0003.rowP113L222S5O0 p w inside
  · subst k
    have same : P113L222S6O0.box = b := Option.some.inj (sourceP113L222S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0003.rowP113L222S6O0 p w inside
  · subst k
    have same : P113L222S7O0.box = b := Option.some.inj (sourceP113L222S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0003.rowP113L222S7O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0113Block0003
