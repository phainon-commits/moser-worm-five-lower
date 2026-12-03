import Cloud.Route.Crop.AppliedLinksPart0782Block0001
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0782Block0001
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((782,1246,9,0),P782L1246S9O0.box),((782,1246,10,0),P782L1246S10O0.box),((782,1246,11,0),P782L1246S11O0.box),((782,1246,12,0),P782L1246S12O0.box),((782,1246,13,0),P782L1246S13O0.box),((782,1246,14,0),P782L1246S14O0.box),((782,1246,15,0),P782L1246S15O0.box),((782,1246,16,0),P782L1246S16O0.box),((782,1246,17,0),P782L1246S17O0.box),((782,1246,18,0),P782L1246S18O0.box),((782,1246,20,0),P782L1246S20O0.box),((782,1246,21,0),P782L1246S21O0.box),((782,1246,22,0),P782L1246S22O0.box),((782,1246,23,0),P782L1246S23O0.box),((782,1246,24,0),P782L1246S24O0.box),((782,1269,0,0),P782L1269S0O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP782L1246S9O0 : source (782,1246,9,0) = some P782L1246S9O0.box := by decide +kernel
theorem sourceP782L1246S10O0 : source (782,1246,10,0) = some P782L1246S10O0.box := by decide +kernel
theorem sourceP782L1246S11O0 : source (782,1246,11,0) = some P782L1246S11O0.box := by decide +kernel
theorem sourceP782L1246S12O0 : source (782,1246,12,0) = some P782L1246S12O0.box := by decide +kernel
theorem sourceP782L1246S13O0 : source (782,1246,13,0) = some P782L1246S13O0.box := by decide +kernel
theorem sourceP782L1246S14O0 : source (782,1246,14,0) = some P782L1246S14O0.box := by decide +kernel
theorem sourceP782L1246S15O0 : source (782,1246,15,0) = some P782L1246S15O0.box := by decide +kernel
theorem sourceP782L1246S16O0 : source (782,1246,16,0) = some P782L1246S16O0.box := by decide +kernel
theorem sourceP782L1246S17O0 : source (782,1246,17,0) = some P782L1246S17O0.box := by decide +kernel
theorem sourceP782L1246S18O0 : source (782,1246,18,0) = some P782L1246S18O0.box := by decide +kernel
theorem sourceP782L1246S20O0 : source (782,1246,20,0) = some P782L1246S20O0.box := by decide +kernel
theorem sourceP782L1246S21O0 : source (782,1246,21,0) = some P782L1246S21O0.box := by decide +kernel
theorem sourceP782L1246S22O0 : source (782,1246,22,0) = some P782L1246S22O0.box := by decide +kernel
theorem sourceP782L1246S23O0 : source (782,1246,23,0) = some P782L1246S23O0.box := by decide +kernel
theorem sourceP782L1246S24O0 : source (782,1246,24,0) = some P782L1246S24O0.box := by decide +kernel
theorem sourceP782L1269S0O0 : source (782,1269,0,0) = some P782L1269S0O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (782,1246,9,0) ∨ k = (782,1246,10,0) ∨ k = (782,1246,11,0) ∨ k = (782,1246,12,0) ∨ k = (782,1246,13,0) ∨ k = (782,1246,14,0) ∨ k = (782,1246,15,0) ∨ k = (782,1246,16,0) ∨ k = (782,1246,17,0) ∨ k = (782,1246,18,0) ∨ k = (782,1246,20,0) ∨ k = (782,1246,21,0) ∨ k = (782,1246,22,0) ∨ k = (782,1246,23,0) ∨ k = (782,1246,24,0) ∨ k = (782,1269,0,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0782.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P782L1246S9O0.box = b := Option.some.inj (sourceP782L1246S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0782Block0001.rowP782L1246S9O0 p w inside
  · subst k
    have same : P782L1246S10O0.box = b := Option.some.inj (sourceP782L1246S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0782Block0001.rowP782L1246S10O0 p w inside
  · subst k
    have same : P782L1246S11O0.box = b := Option.some.inj (sourceP782L1246S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0782Block0001.rowP782L1246S11O0 p w inside
  · subst k
    have same : P782L1246S12O0.box = b := Option.some.inj (sourceP782L1246S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0782Block0001.rowP782L1246S12O0 p w inside
  · subst k
    have same : P782L1246S13O0.box = b := Option.some.inj (sourceP782L1246S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0782Block0001.rowP782L1246S13O0 p w inside
  · subst k
    have same : P782L1246S14O0.box = b := Option.some.inj (sourceP782L1246S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0782Block0001.rowP782L1246S14O0 p w inside
  · subst k
    have same : P782L1246S15O0.box = b := Option.some.inj (sourceP782L1246S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0782Block0001.rowP782L1246S15O0 p w inside
  · subst k
    have same : P782L1246S16O0.box = b := Option.some.inj (sourceP782L1246S16O0.symm.trans found)
    subst b
    exact AppliedLinksPart0782Block0001.rowP782L1246S16O0 p w inside
  · subst k
    have same : P782L1246S17O0.box = b := Option.some.inj (sourceP782L1246S17O0.symm.trans found)
    subst b
    exact AppliedLinksPart0782Block0001.rowP782L1246S17O0 p w inside
  · subst k
    have same : P782L1246S18O0.box = b := Option.some.inj (sourceP782L1246S18O0.symm.trans found)
    subst b
    exact AppliedLinksPart0782Block0001.rowP782L1246S18O0 p w inside
  · subst k
    have same : P782L1246S20O0.box = b := Option.some.inj (sourceP782L1246S20O0.symm.trans found)
    subst b
    exact AppliedLinksPart0782Block0001.rowP782L1246S20O0 p w inside
  · subst k
    have same : P782L1246S21O0.box = b := Option.some.inj (sourceP782L1246S21O0.symm.trans found)
    subst b
    exact AppliedLinksPart0782Block0001.rowP782L1246S21O0 p w inside
  · subst k
    have same : P782L1246S22O0.box = b := Option.some.inj (sourceP782L1246S22O0.symm.trans found)
    subst b
    exact AppliedLinksPart0782Block0001.rowP782L1246S22O0 p w inside
  · subst k
    have same : P782L1246S23O0.box = b := Option.some.inj (sourceP782L1246S23O0.symm.trans found)
    subst b
    exact AppliedLinksPart0782Block0001.rowP782L1246S23O0 p w inside
  · subst k
    have same : P782L1246S24O0.box = b := Option.some.inj (sourceP782L1246S24O0.symm.trans found)
    subst b
    exact AppliedLinksPart0782Block0001.rowP782L1246S24O0 p w inside
  · subst k
    have same : P782L1269S0O0.box = b := Option.some.inj (sourceP782L1269S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0782Block0001.rowP782L1269S0O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0782Block0001
