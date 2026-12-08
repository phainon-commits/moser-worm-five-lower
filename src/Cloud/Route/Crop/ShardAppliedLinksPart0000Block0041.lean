import Cloud.Route.Crop.AppliedLinksPart0000Block0041
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0000Block0041
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((0,11807,21,0),P0L11807S21O0.box),((0,11807,22,0),P0L11807S22O0.box),((0,11807,23,0),P0L11807S23O0.box),((0,11807,24,0),P0L11807S24O0.box),((0,11807,25,0),P0L11807S25O0.box),((0,11807,26,0),P0L11807S26O0.box),((0,11807,27,0),P0L11807S27O0.box),((0,11810,0,0),P0L11810S0O0.box),((0,11810,2,0),P0L11810S2O0.box),((0,11810,4,0),P0L11810S4O0.box),((0,11810,5,0),P0L11810S5O0.box),((0,11810,6,0),P0L11810S6O0.box),((0,11810,7,0),P0L11810S7O0.box),((0,11810,10,0),P0L11810S10O0.box),((0,11816,0,0),P0L11816S0O0.box),((0,11816,1,0),P0L11816S1O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP0L11807S21O0 : source (0,11807,21,0) = some P0L11807S21O0.box := by decide +kernel
theorem sourceP0L11807S22O0 : source (0,11807,22,0) = some P0L11807S22O0.box := by decide +kernel
theorem sourceP0L11807S23O0 : source (0,11807,23,0) = some P0L11807S23O0.box := by decide +kernel
theorem sourceP0L11807S24O0 : source (0,11807,24,0) = some P0L11807S24O0.box := by decide +kernel
theorem sourceP0L11807S25O0 : source (0,11807,25,0) = some P0L11807S25O0.box := by decide +kernel
theorem sourceP0L11807S26O0 : source (0,11807,26,0) = some P0L11807S26O0.box := by decide +kernel
theorem sourceP0L11807S27O0 : source (0,11807,27,0) = some P0L11807S27O0.box := by decide +kernel
theorem sourceP0L11810S0O0 : source (0,11810,0,0) = some P0L11810S0O0.box := by decide +kernel
theorem sourceP0L11810S2O0 : source (0,11810,2,0) = some P0L11810S2O0.box := by decide +kernel
theorem sourceP0L11810S4O0 : source (0,11810,4,0) = some P0L11810S4O0.box := by decide +kernel
theorem sourceP0L11810S5O0 : source (0,11810,5,0) = some P0L11810S5O0.box := by decide +kernel
theorem sourceP0L11810S6O0 : source (0,11810,6,0) = some P0L11810S6O0.box := by decide +kernel
theorem sourceP0L11810S7O0 : source (0,11810,7,0) = some P0L11810S7O0.box := by decide +kernel
theorem sourceP0L11810S10O0 : source (0,11810,10,0) = some P0L11810S10O0.box := by decide +kernel
theorem sourceP0L11816S0O0 : source (0,11816,0,0) = some P0L11816S0O0.box := by decide +kernel
theorem sourceP0L11816S1O0 : source (0,11816,1,0) = some P0L11816S1O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (0,11807,21,0) ∨ k = (0,11807,22,0) ∨ k = (0,11807,23,0) ∨ k = (0,11807,24,0) ∨ k = (0,11807,25,0) ∨ k = (0,11807,26,0) ∨ k = (0,11807,27,0) ∨ k = (0,11810,0,0) ∨ k = (0,11810,2,0) ∨ k = (0,11810,4,0) ∨ k = (0,11810,5,0) ∨ k = (0,11810,6,0) ∨ k = (0,11810,7,0) ∨ k = (0,11810,10,0) ∨ k = (0,11816,0,0) ∨ k = (0,11816,1,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0000.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P0L11807S21O0.box = b := Option.some.inj (sourceP0L11807S21O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0041.rowP0L11807S21O0 p w inside
  · subst k
    have same : P0L11807S22O0.box = b := Option.some.inj (sourceP0L11807S22O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0041.rowP0L11807S22O0 p w inside
  · subst k
    have same : P0L11807S23O0.box = b := Option.some.inj (sourceP0L11807S23O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0041.rowP0L11807S23O0 p w inside
  · subst k
    have same : P0L11807S24O0.box = b := Option.some.inj (sourceP0L11807S24O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0041.rowP0L11807S24O0 p w inside
  · subst k
    have same : P0L11807S25O0.box = b := Option.some.inj (sourceP0L11807S25O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0041.rowP0L11807S25O0 p w inside
  · subst k
    have same : P0L11807S26O0.box = b := Option.some.inj (sourceP0L11807S26O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0041.rowP0L11807S26O0 p w inside
  · subst k
    have same : P0L11807S27O0.box = b := Option.some.inj (sourceP0L11807S27O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0041.rowP0L11807S27O0 p w inside
  · subst k
    have same : P0L11810S0O0.box = b := Option.some.inj (sourceP0L11810S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0041.rowP0L11810S0O0 p w inside
  · subst k
    have same : P0L11810S2O0.box = b := Option.some.inj (sourceP0L11810S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0041.rowP0L11810S2O0 p w inside
  · subst k
    have same : P0L11810S4O0.box = b := Option.some.inj (sourceP0L11810S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0041.rowP0L11810S4O0 p w inside
  · subst k
    have same : P0L11810S5O0.box = b := Option.some.inj (sourceP0L11810S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0041.rowP0L11810S5O0 p w inside
  · subst k
    have same : P0L11810S6O0.box = b := Option.some.inj (sourceP0L11810S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0041.rowP0L11810S6O0 p w inside
  · subst k
    have same : P0L11810S7O0.box = b := Option.some.inj (sourceP0L11810S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0041.rowP0L11810S7O0 p w inside
  · subst k
    have same : P0L11810S10O0.box = b := Option.some.inj (sourceP0L11810S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0041.rowP0L11810S10O0 p w inside
  · subst k
    have same : P0L11816S0O0.box = b := Option.some.inj (sourceP0L11816S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0041.rowP0L11816S0O0 p w inside
  · subst k
    have same : P0L11816S1O0.box = b := Option.some.inj (sourceP0L11816S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0041.rowP0L11816S1O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0000Block0041
