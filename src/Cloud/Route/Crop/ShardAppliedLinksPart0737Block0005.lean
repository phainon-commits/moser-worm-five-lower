import Cloud.Route.Crop.AppliedLinksPart0737Block0005
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0737Block0005
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((737,1032,4,0),P737L1032S4O0.box),((737,1032,5,0),P737L1032S5O0.box),((737,1032,6,0),P737L1032S6O0.box),((737,1032,7,0),P737L1032S7O0.box),((737,1032,8,0),P737L1032S8O0.box),((737,1032,9,0),P737L1032S9O0.box),((737,1032,11,0),P737L1032S11O0.box),((737,1032,12,0),P737L1032S12O0.box),((737,1032,13,0),P737L1032S13O0.box),((737,1032,14,0),P737L1032S14O0.box),((737,1032,16,0),P737L1032S16O0.box),((737,1032,17,0),P737L1032S17O0.box),((737,1032,18,0),P737L1032S18O0.box),((737,1032,19,0),P737L1032S19O0.box),((737,1032,20,0),P737L1032S20O0.box),((737,1032,21,0),P737L1032S21O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP737L1032S4O0 : source (737,1032,4,0) = some P737L1032S4O0.box := by decide +kernel
theorem sourceP737L1032S5O0 : source (737,1032,5,0) = some P737L1032S5O0.box := by decide +kernel
theorem sourceP737L1032S6O0 : source (737,1032,6,0) = some P737L1032S6O0.box := by decide +kernel
theorem sourceP737L1032S7O0 : source (737,1032,7,0) = some P737L1032S7O0.box := by decide +kernel
theorem sourceP737L1032S8O0 : source (737,1032,8,0) = some P737L1032S8O0.box := by decide +kernel
theorem sourceP737L1032S9O0 : source (737,1032,9,0) = some P737L1032S9O0.box := by decide +kernel
theorem sourceP737L1032S11O0 : source (737,1032,11,0) = some P737L1032S11O0.box := by decide +kernel
theorem sourceP737L1032S12O0 : source (737,1032,12,0) = some P737L1032S12O0.box := by decide +kernel
theorem sourceP737L1032S13O0 : source (737,1032,13,0) = some P737L1032S13O0.box := by decide +kernel
theorem sourceP737L1032S14O0 : source (737,1032,14,0) = some P737L1032S14O0.box := by decide +kernel
theorem sourceP737L1032S16O0 : source (737,1032,16,0) = some P737L1032S16O0.box := by decide +kernel
theorem sourceP737L1032S17O0 : source (737,1032,17,0) = some P737L1032S17O0.box := by decide +kernel
theorem sourceP737L1032S18O0 : source (737,1032,18,0) = some P737L1032S18O0.box := by decide +kernel
theorem sourceP737L1032S19O0 : source (737,1032,19,0) = some P737L1032S19O0.box := by decide +kernel
theorem sourceP737L1032S20O0 : source (737,1032,20,0) = some P737L1032S20O0.box := by decide +kernel
theorem sourceP737L1032S21O0 : source (737,1032,21,0) = some P737L1032S21O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (737,1032,4,0) ∨ k = (737,1032,5,0) ∨ k = (737,1032,6,0) ∨ k = (737,1032,7,0) ∨ k = (737,1032,8,0) ∨ k = (737,1032,9,0) ∨ k = (737,1032,11,0) ∨ k = (737,1032,12,0) ∨ k = (737,1032,13,0) ∨ k = (737,1032,14,0) ∨ k = (737,1032,16,0) ∨ k = (737,1032,17,0) ∨ k = (737,1032,18,0) ∨ k = (737,1032,19,0) ∨ k = (737,1032,20,0) ∨ k = (737,1032,21,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0737.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P737L1032S4O0.box = b := Option.some.inj (sourceP737L1032S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0737Block0005.rowP737L1032S4O0 p w inside
  · subst k
    have same : P737L1032S5O0.box = b := Option.some.inj (sourceP737L1032S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0737Block0005.rowP737L1032S5O0 p w inside
  · subst k
    have same : P737L1032S6O0.box = b := Option.some.inj (sourceP737L1032S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0737Block0005.rowP737L1032S6O0 p w inside
  · subst k
    have same : P737L1032S7O0.box = b := Option.some.inj (sourceP737L1032S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0737Block0005.rowP737L1032S7O0 p w inside
  · subst k
    have same : P737L1032S8O0.box = b := Option.some.inj (sourceP737L1032S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0737Block0005.rowP737L1032S8O0 p w inside
  · subst k
    have same : P737L1032S9O0.box = b := Option.some.inj (sourceP737L1032S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0737Block0005.rowP737L1032S9O0 p w inside
  · subst k
    have same : P737L1032S11O0.box = b := Option.some.inj (sourceP737L1032S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0737Block0005.rowP737L1032S11O0 p w inside
  · subst k
    have same : P737L1032S12O0.box = b := Option.some.inj (sourceP737L1032S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0737Block0005.rowP737L1032S12O0 p w inside
  · subst k
    have same : P737L1032S13O0.box = b := Option.some.inj (sourceP737L1032S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0737Block0005.rowP737L1032S13O0 p w inside
  · subst k
    have same : P737L1032S14O0.box = b := Option.some.inj (sourceP737L1032S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0737Block0005.rowP737L1032S14O0 p w inside
  · subst k
    have same : P737L1032S16O0.box = b := Option.some.inj (sourceP737L1032S16O0.symm.trans found)
    subst b
    exact AppliedLinksPart0737Block0005.rowP737L1032S16O0 p w inside
  · subst k
    have same : P737L1032S17O0.box = b := Option.some.inj (sourceP737L1032S17O0.symm.trans found)
    subst b
    exact AppliedLinksPart0737Block0005.rowP737L1032S17O0 p w inside
  · subst k
    have same : P737L1032S18O0.box = b := Option.some.inj (sourceP737L1032S18O0.symm.trans found)
    subst b
    exact AppliedLinksPart0737Block0005.rowP737L1032S18O0 p w inside
  · subst k
    have same : P737L1032S19O0.box = b := Option.some.inj (sourceP737L1032S19O0.symm.trans found)
    subst b
    exact AppliedLinksPart0737Block0005.rowP737L1032S19O0 p w inside
  · subst k
    have same : P737L1032S20O0.box = b := Option.some.inj (sourceP737L1032S20O0.symm.trans found)
    subst b
    exact AppliedLinksPart0737Block0005.rowP737L1032S20O0 p w inside
  · subst k
    have same : P737L1032S21O0.box = b := Option.some.inj (sourceP737L1032S21O0.symm.trans found)
    subst b
    exact AppliedLinksPart0737Block0005.rowP737L1032S21O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0737Block0005
