import Cloud.Route.Crop.AppliedLinksPart0515Block0001
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0515Block0001
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((515,999,4,0),P515L999S4O0.box),((515,999,5,0),P515L999S5O0.box),((515,999,6,0),P515L999S6O0.box),((515,999,7,0),P515L999S7O0.box),((515,999,11,0),P515L999S11O0.box),((515,999,12,0),P515L999S12O0.box),((515,999,13,0),P515L999S13O0.box),((515,999,14,0),P515L999S14O0.box),((515,999,15,0),P515L999S15O0.box),((515,999,16,0),P515L999S16O0.box),((515,999,17,0),P515L999S17O0.box),((515,999,18,0),P515L999S18O0.box),((515,999,19,0),P515L999S19O0.box),((515,999,20,0),P515L999S20O0.box),((515,999,21,0),P515L999S21O0.box),((515,999,22,0),P515L999S22O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP515L999S4O0 : source (515,999,4,0) = some P515L999S4O0.box := by decide +kernel
theorem sourceP515L999S5O0 : source (515,999,5,0) = some P515L999S5O0.box := by decide +kernel
theorem sourceP515L999S6O0 : source (515,999,6,0) = some P515L999S6O0.box := by decide +kernel
theorem sourceP515L999S7O0 : source (515,999,7,0) = some P515L999S7O0.box := by decide +kernel
theorem sourceP515L999S11O0 : source (515,999,11,0) = some P515L999S11O0.box := by decide +kernel
theorem sourceP515L999S12O0 : source (515,999,12,0) = some P515L999S12O0.box := by decide +kernel
theorem sourceP515L999S13O0 : source (515,999,13,0) = some P515L999S13O0.box := by decide +kernel
theorem sourceP515L999S14O0 : source (515,999,14,0) = some P515L999S14O0.box := by decide +kernel
theorem sourceP515L999S15O0 : source (515,999,15,0) = some P515L999S15O0.box := by decide +kernel
theorem sourceP515L999S16O0 : source (515,999,16,0) = some P515L999S16O0.box := by decide +kernel
theorem sourceP515L999S17O0 : source (515,999,17,0) = some P515L999S17O0.box := by decide +kernel
theorem sourceP515L999S18O0 : source (515,999,18,0) = some P515L999S18O0.box := by decide +kernel
theorem sourceP515L999S19O0 : source (515,999,19,0) = some P515L999S19O0.box := by decide +kernel
theorem sourceP515L999S20O0 : source (515,999,20,0) = some P515L999S20O0.box := by decide +kernel
theorem sourceP515L999S21O0 : source (515,999,21,0) = some P515L999S21O0.box := by decide +kernel
theorem sourceP515L999S22O0 : source (515,999,22,0) = some P515L999S22O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (515,999,4,0) ∨ k = (515,999,5,0) ∨ k = (515,999,6,0) ∨ k = (515,999,7,0) ∨ k = (515,999,11,0) ∨ k = (515,999,12,0) ∨ k = (515,999,13,0) ∨ k = (515,999,14,0) ∨ k = (515,999,15,0) ∨ k = (515,999,16,0) ∨ k = (515,999,17,0) ∨ k = (515,999,18,0) ∨ k = (515,999,19,0) ∨ k = (515,999,20,0) ∨ k = (515,999,21,0) ∨ k = (515,999,22,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0515.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P515L999S4O0.box = b := Option.some.inj (sourceP515L999S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0001.rowP515L999S4O0 p w inside
  · subst k
    have same : P515L999S5O0.box = b := Option.some.inj (sourceP515L999S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0001.rowP515L999S5O0 p w inside
  · subst k
    have same : P515L999S6O0.box = b := Option.some.inj (sourceP515L999S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0001.rowP515L999S6O0 p w inside
  · subst k
    have same : P515L999S7O0.box = b := Option.some.inj (sourceP515L999S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0001.rowP515L999S7O0 p w inside
  · subst k
    have same : P515L999S11O0.box = b := Option.some.inj (sourceP515L999S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0001.rowP515L999S11O0 p w inside
  · subst k
    have same : P515L999S12O0.box = b := Option.some.inj (sourceP515L999S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0001.rowP515L999S12O0 p w inside
  · subst k
    have same : P515L999S13O0.box = b := Option.some.inj (sourceP515L999S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0001.rowP515L999S13O0 p w inside
  · subst k
    have same : P515L999S14O0.box = b := Option.some.inj (sourceP515L999S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0001.rowP515L999S14O0 p w inside
  · subst k
    have same : P515L999S15O0.box = b := Option.some.inj (sourceP515L999S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0001.rowP515L999S15O0 p w inside
  · subst k
    have same : P515L999S16O0.box = b := Option.some.inj (sourceP515L999S16O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0001.rowP515L999S16O0 p w inside
  · subst k
    have same : P515L999S17O0.box = b := Option.some.inj (sourceP515L999S17O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0001.rowP515L999S17O0 p w inside
  · subst k
    have same : P515L999S18O0.box = b := Option.some.inj (sourceP515L999S18O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0001.rowP515L999S18O0 p w inside
  · subst k
    have same : P515L999S19O0.box = b := Option.some.inj (sourceP515L999S19O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0001.rowP515L999S19O0 p w inside
  · subst k
    have same : P515L999S20O0.box = b := Option.some.inj (sourceP515L999S20O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0001.rowP515L999S20O0 p w inside
  · subst k
    have same : P515L999S21O0.box = b := Option.some.inj (sourceP515L999S21O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0001.rowP515L999S21O0 p w inside
  · subst k
    have same : P515L999S22O0.box = b := Option.some.inj (sourceP515L999S22O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0001.rowP515L999S22O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0515Block0001
