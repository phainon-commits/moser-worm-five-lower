import Cloud.Route.Crop.AppliedLinksPart1020Block0001
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart1020Block0001
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((1020,47,10,0),P1020L47S10O0.box),((1020,47,12,0),P1020L47S12O0.box),((1020,47,13,0),P1020L47S13O0.box),((1020,47,14,0),P1020L47S14O0.box),((1020,47,15,0),P1020L47S15O0.box),((1020,47,16,0),P1020L47S16O0.box),((1020,47,17,0),P1020L47S17O0.box),((1020,47,18,0),P1020L47S18O0.box),((1020,47,20,0),P1020L47S20O0.box),((1020,47,21,0),P1020L47S21O0.box),((1020,47,22,0),P1020L47S22O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP1020L47S10O0 : source (1020,47,10,0) = some P1020L47S10O0.box := by decide +kernel
theorem sourceP1020L47S12O0 : source (1020,47,12,0) = some P1020L47S12O0.box := by decide +kernel
theorem sourceP1020L47S13O0 : source (1020,47,13,0) = some P1020L47S13O0.box := by decide +kernel
theorem sourceP1020L47S14O0 : source (1020,47,14,0) = some P1020L47S14O0.box := by decide +kernel
theorem sourceP1020L47S15O0 : source (1020,47,15,0) = some P1020L47S15O0.box := by decide +kernel
theorem sourceP1020L47S16O0 : source (1020,47,16,0) = some P1020L47S16O0.box := by decide +kernel
theorem sourceP1020L47S17O0 : source (1020,47,17,0) = some P1020L47S17O0.box := by decide +kernel
theorem sourceP1020L47S18O0 : source (1020,47,18,0) = some P1020L47S18O0.box := by decide +kernel
theorem sourceP1020L47S20O0 : source (1020,47,20,0) = some P1020L47S20O0.box := by decide +kernel
theorem sourceP1020L47S21O0 : source (1020,47,21,0) = some P1020L47S21O0.box := by decide +kernel
theorem sourceP1020L47S22O0 : source (1020,47,22,0) = some P1020L47S22O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (1020,47,10,0) ∨ k = (1020,47,12,0) ∨ k = (1020,47,13,0) ∨ k = (1020,47,14,0) ∨ k = (1020,47,15,0) ∨ k = (1020,47,16,0) ∨ k = (1020,47,17,0) ∨ k = (1020,47,18,0) ∨ k = (1020,47,20,0) ∨ k = (1020,47,21,0) ∨ k = (1020,47,22,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target1020.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10
  · subst k
    have same : P1020L47S10O0.box = b := Option.some.inj (sourceP1020L47S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart1020Block0001.rowP1020L47S10O0 p w inside
  · subst k
    have same : P1020L47S12O0.box = b := Option.some.inj (sourceP1020L47S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart1020Block0001.rowP1020L47S12O0 p w inside
  · subst k
    have same : P1020L47S13O0.box = b := Option.some.inj (sourceP1020L47S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart1020Block0001.rowP1020L47S13O0 p w inside
  · subst k
    have same : P1020L47S14O0.box = b := Option.some.inj (sourceP1020L47S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart1020Block0001.rowP1020L47S14O0 p w inside
  · subst k
    have same : P1020L47S15O0.box = b := Option.some.inj (sourceP1020L47S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart1020Block0001.rowP1020L47S15O0 p w inside
  · subst k
    have same : P1020L47S16O0.box = b := Option.some.inj (sourceP1020L47S16O0.symm.trans found)
    subst b
    exact AppliedLinksPart1020Block0001.rowP1020L47S16O0 p w inside
  · subst k
    have same : P1020L47S17O0.box = b := Option.some.inj (sourceP1020L47S17O0.symm.trans found)
    subst b
    exact AppliedLinksPart1020Block0001.rowP1020L47S17O0 p w inside
  · subst k
    have same : P1020L47S18O0.box = b := Option.some.inj (sourceP1020L47S18O0.symm.trans found)
    subst b
    exact AppliedLinksPart1020Block0001.rowP1020L47S18O0 p w inside
  · subst k
    have same : P1020L47S20O0.box = b := Option.some.inj (sourceP1020L47S20O0.symm.trans found)
    subst b
    exact AppliedLinksPart1020Block0001.rowP1020L47S20O0 p w inside
  · subst k
    have same : P1020L47S21O0.box = b := Option.some.inj (sourceP1020L47S21O0.symm.trans found)
    subst b
    exact AppliedLinksPart1020Block0001.rowP1020L47S21O0 p w inside
  · subst k
    have same : P1020L47S22O0.box = b := Option.some.inj (sourceP1020L47S22O0.symm.trans found)
    subst b
    exact AppliedLinksPart1020Block0001.rowP1020L47S22O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart1020Block0001
