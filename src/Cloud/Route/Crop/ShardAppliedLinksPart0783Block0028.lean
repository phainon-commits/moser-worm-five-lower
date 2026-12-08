import Cloud.Route.Crop.AppliedLinksPart0783Block0028
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0783Block0028
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((783,3029,4,0),P783L3029S4O0.box),((783,3029,5,0),P783L3029S5O0.box),((783,3029,6,0),P783L3029S6O0.box),((783,3067,0,0),P783L3067S0O0.box),((783,3067,1,0),P783L3067S1O0.box),((783,3067,2,0),P783L3067S2O0.box),((783,3067,5,0),P783L3067S5O0.box),((783,3067,6,0),P783L3067S6O0.box),((783,3067,7,0),P783L3067S7O0.box),((783,3067,13,0),P783L3067S13O0.box),((783,3067,14,0),P783L3067S14O0.box),((783,3067,15,0),P783L3067S15O0.box),((783,3067,16,0),P783L3067S16O0.box),((783,3067,17,0),P783L3067S17O0.box),((783,3067,18,0),P783L3067S18O0.box),((783,3067,22,0),P783L3067S22O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP783L3029S4O0 : source (783,3029,4,0) = some P783L3029S4O0.box := by decide +kernel
theorem sourceP783L3029S5O0 : source (783,3029,5,0) = some P783L3029S5O0.box := by decide +kernel
theorem sourceP783L3029S6O0 : source (783,3029,6,0) = some P783L3029S6O0.box := by decide +kernel
theorem sourceP783L3067S0O0 : source (783,3067,0,0) = some P783L3067S0O0.box := by decide +kernel
theorem sourceP783L3067S1O0 : source (783,3067,1,0) = some P783L3067S1O0.box := by decide +kernel
theorem sourceP783L3067S2O0 : source (783,3067,2,0) = some P783L3067S2O0.box := by decide +kernel
theorem sourceP783L3067S5O0 : source (783,3067,5,0) = some P783L3067S5O0.box := by decide +kernel
theorem sourceP783L3067S6O0 : source (783,3067,6,0) = some P783L3067S6O0.box := by decide +kernel
theorem sourceP783L3067S7O0 : source (783,3067,7,0) = some P783L3067S7O0.box := by decide +kernel
theorem sourceP783L3067S13O0 : source (783,3067,13,0) = some P783L3067S13O0.box := by decide +kernel
theorem sourceP783L3067S14O0 : source (783,3067,14,0) = some P783L3067S14O0.box := by decide +kernel
theorem sourceP783L3067S15O0 : source (783,3067,15,0) = some P783L3067S15O0.box := by decide +kernel
theorem sourceP783L3067S16O0 : source (783,3067,16,0) = some P783L3067S16O0.box := by decide +kernel
theorem sourceP783L3067S17O0 : source (783,3067,17,0) = some P783L3067S17O0.box := by decide +kernel
theorem sourceP783L3067S18O0 : source (783,3067,18,0) = some P783L3067S18O0.box := by decide +kernel
theorem sourceP783L3067S22O0 : source (783,3067,22,0) = some P783L3067S22O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (783,3029,4,0) ∨ k = (783,3029,5,0) ∨ k = (783,3029,6,0) ∨ k = (783,3067,0,0) ∨ k = (783,3067,1,0) ∨ k = (783,3067,2,0) ∨ k = (783,3067,5,0) ∨ k = (783,3067,6,0) ∨ k = (783,3067,7,0) ∨ k = (783,3067,13,0) ∨ k = (783,3067,14,0) ∨ k = (783,3067,15,0) ∨ k = (783,3067,16,0) ∨ k = (783,3067,17,0) ∨ k = (783,3067,18,0) ∨ k = (783,3067,22,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0783.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P783L3029S4O0.box = b := Option.some.inj (sourceP783L3029S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0028.rowP783L3029S4O0 p w inside
  · subst k
    have same : P783L3029S5O0.box = b := Option.some.inj (sourceP783L3029S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0028.rowP783L3029S5O0 p w inside
  · subst k
    have same : P783L3029S6O0.box = b := Option.some.inj (sourceP783L3029S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0028.rowP783L3029S6O0 p w inside
  · subst k
    have same : P783L3067S0O0.box = b := Option.some.inj (sourceP783L3067S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0028.rowP783L3067S0O0 p w inside
  · subst k
    have same : P783L3067S1O0.box = b := Option.some.inj (sourceP783L3067S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0028.rowP783L3067S1O0 p w inside
  · subst k
    have same : P783L3067S2O0.box = b := Option.some.inj (sourceP783L3067S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0028.rowP783L3067S2O0 p w inside
  · subst k
    have same : P783L3067S5O0.box = b := Option.some.inj (sourceP783L3067S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0028.rowP783L3067S5O0 p w inside
  · subst k
    have same : P783L3067S6O0.box = b := Option.some.inj (sourceP783L3067S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0028.rowP783L3067S6O0 p w inside
  · subst k
    have same : P783L3067S7O0.box = b := Option.some.inj (sourceP783L3067S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0028.rowP783L3067S7O0 p w inside
  · subst k
    have same : P783L3067S13O0.box = b := Option.some.inj (sourceP783L3067S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0028.rowP783L3067S13O0 p w inside
  · subst k
    have same : P783L3067S14O0.box = b := Option.some.inj (sourceP783L3067S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0028.rowP783L3067S14O0 p w inside
  · subst k
    have same : P783L3067S15O0.box = b := Option.some.inj (sourceP783L3067S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0028.rowP783L3067S15O0 p w inside
  · subst k
    have same : P783L3067S16O0.box = b := Option.some.inj (sourceP783L3067S16O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0028.rowP783L3067S16O0 p w inside
  · subst k
    have same : P783L3067S17O0.box = b := Option.some.inj (sourceP783L3067S17O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0028.rowP783L3067S17O0 p w inside
  · subst k
    have same : P783L3067S18O0.box = b := Option.some.inj (sourceP783L3067S18O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0028.rowP783L3067S18O0 p w inside
  · subst k
    have same : P783L3067S22O0.box = b := Option.some.inj (sourceP783L3067S22O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0028.rowP783L3067S22O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0783Block0028
