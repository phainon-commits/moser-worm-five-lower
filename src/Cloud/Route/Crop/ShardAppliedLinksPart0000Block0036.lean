import Cloud.Route.Crop.AppliedLinksPart0000Block0036
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0000Block0036
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((0,11616,2,0),P0L11616S2O0.box),((0,11616,4,0),P0L11616S4O0.box),((0,11616,5,0),P0L11616S5O0.box),((0,11616,7,0),P0L11616S7O0.box),((0,11617,0,0),P0L11617S0O0.box),((0,11617,1,0),P0L11617S1O0.box),((0,11617,2,0),P0L11617S2O0.box),((0,11617,5,0),P0L11617S5O0.box),((0,11617,6,0),P0L11617S6O0.box),((0,11619,0,0),P0L11619S0O0.box),((0,11619,1,0),P0L11619S1O0.box),((0,11619,4,0),P0L11619S4O0.box),((0,11621,0,0),P0L11621S0O0.box),((0,11621,1,0),P0L11621S1O0.box),((0,11621,2,0),P0L11621S2O0.box),((0,11621,5,0),P0L11621S5O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP0L11616S2O0 : source (0,11616,2,0) = some P0L11616S2O0.box := by decide +kernel
theorem sourceP0L11616S4O0 : source (0,11616,4,0) = some P0L11616S4O0.box := by decide +kernel
theorem sourceP0L11616S5O0 : source (0,11616,5,0) = some P0L11616S5O0.box := by decide +kernel
theorem sourceP0L11616S7O0 : source (0,11616,7,0) = some P0L11616S7O0.box := by decide +kernel
theorem sourceP0L11617S0O0 : source (0,11617,0,0) = some P0L11617S0O0.box := by decide +kernel
theorem sourceP0L11617S1O0 : source (0,11617,1,0) = some P0L11617S1O0.box := by decide +kernel
theorem sourceP0L11617S2O0 : source (0,11617,2,0) = some P0L11617S2O0.box := by decide +kernel
theorem sourceP0L11617S5O0 : source (0,11617,5,0) = some P0L11617S5O0.box := by decide +kernel
theorem sourceP0L11617S6O0 : source (0,11617,6,0) = some P0L11617S6O0.box := by decide +kernel
theorem sourceP0L11619S0O0 : source (0,11619,0,0) = some P0L11619S0O0.box := by decide +kernel
theorem sourceP0L11619S1O0 : source (0,11619,1,0) = some P0L11619S1O0.box := by decide +kernel
theorem sourceP0L11619S4O0 : source (0,11619,4,0) = some P0L11619S4O0.box := by decide +kernel
theorem sourceP0L11621S0O0 : source (0,11621,0,0) = some P0L11621S0O0.box := by decide +kernel
theorem sourceP0L11621S1O0 : source (0,11621,1,0) = some P0L11621S1O0.box := by decide +kernel
theorem sourceP0L11621S2O0 : source (0,11621,2,0) = some P0L11621S2O0.box := by decide +kernel
theorem sourceP0L11621S5O0 : source (0,11621,5,0) = some P0L11621S5O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (0,11616,2,0) ∨ k = (0,11616,4,0) ∨ k = (0,11616,5,0) ∨ k = (0,11616,7,0) ∨ k = (0,11617,0,0) ∨ k = (0,11617,1,0) ∨ k = (0,11617,2,0) ∨ k = (0,11617,5,0) ∨ k = (0,11617,6,0) ∨ k = (0,11619,0,0) ∨ k = (0,11619,1,0) ∨ k = (0,11619,4,0) ∨ k = (0,11621,0,0) ∨ k = (0,11621,1,0) ∨ k = (0,11621,2,0) ∨ k = (0,11621,5,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0000.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P0L11616S2O0.box = b := Option.some.inj (sourceP0L11616S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0036.rowP0L11616S2O0 p w inside
  · subst k
    have same : P0L11616S4O0.box = b := Option.some.inj (sourceP0L11616S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0036.rowP0L11616S4O0 p w inside
  · subst k
    have same : P0L11616S5O0.box = b := Option.some.inj (sourceP0L11616S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0036.rowP0L11616S5O0 p w inside
  · subst k
    have same : P0L11616S7O0.box = b := Option.some.inj (sourceP0L11616S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0036.rowP0L11616S7O0 p w inside
  · subst k
    have same : P0L11617S0O0.box = b := Option.some.inj (sourceP0L11617S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0036.rowP0L11617S0O0 p w inside
  · subst k
    have same : P0L11617S1O0.box = b := Option.some.inj (sourceP0L11617S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0036.rowP0L11617S1O0 p w inside
  · subst k
    have same : P0L11617S2O0.box = b := Option.some.inj (sourceP0L11617S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0036.rowP0L11617S2O0 p w inside
  · subst k
    have same : P0L11617S5O0.box = b := Option.some.inj (sourceP0L11617S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0036.rowP0L11617S5O0 p w inside
  · subst k
    have same : P0L11617S6O0.box = b := Option.some.inj (sourceP0L11617S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0036.rowP0L11617S6O0 p w inside
  · subst k
    have same : P0L11619S0O0.box = b := Option.some.inj (sourceP0L11619S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0036.rowP0L11619S0O0 p w inside
  · subst k
    have same : P0L11619S1O0.box = b := Option.some.inj (sourceP0L11619S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0036.rowP0L11619S1O0 p w inside
  · subst k
    have same : P0L11619S4O0.box = b := Option.some.inj (sourceP0L11619S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0036.rowP0L11619S4O0 p w inside
  · subst k
    have same : P0L11621S0O0.box = b := Option.some.inj (sourceP0L11621S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0036.rowP0L11621S0O0 p w inside
  · subst k
    have same : P0L11621S1O0.box = b := Option.some.inj (sourceP0L11621S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0036.rowP0L11621S1O0 p w inside
  · subst k
    have same : P0L11621S2O0.box = b := Option.some.inj (sourceP0L11621S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0036.rowP0L11621S2O0 p w inside
  · subst k
    have same : P0L11621S5O0.box = b := Option.some.inj (sourceP0L11621S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0036.rowP0L11621S5O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0000Block0036
