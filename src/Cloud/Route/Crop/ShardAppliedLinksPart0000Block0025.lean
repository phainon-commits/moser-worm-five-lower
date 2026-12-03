import Cloud.Route.Crop.AppliedLinksPart0000Block0025
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0000Block0025
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((0,10013,8,0),P0L10013S8O0.box),((0,10013,9,0),P0L10013S9O0.box),((0,10013,10,0),P0L10013S10O0.box),((0,10013,11,0),P0L10013S11O0.box),((0,10013,12,0),P0L10013S12O0.box),((0,10013,13,0),P0L10013S13O0.box),((0,10013,14,0),P0L10013S14O0.box),((0,10013,15,0),P0L10013S15O0.box),((0,10013,16,0),P0L10013S16O0.box),((0,10013,17,0),P0L10013S17O0.box),((0,10013,18,0),P0L10013S18O0.box),((0,10013,20,0),P0L10013S20O0.box),((0,10013,21,0),P0L10013S21O0.box),((0,10013,22,0),P0L10013S22O0.box),((0,10013,25,0),P0L10013S25O0.box),((0,10013,27,0),P0L10013S27O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP0L10013S8O0 : source (0,10013,8,0) = some P0L10013S8O0.box := by decide +kernel
theorem sourceP0L10013S9O0 : source (0,10013,9,0) = some P0L10013S9O0.box := by decide +kernel
theorem sourceP0L10013S10O0 : source (0,10013,10,0) = some P0L10013S10O0.box := by decide +kernel
theorem sourceP0L10013S11O0 : source (0,10013,11,0) = some P0L10013S11O0.box := by decide +kernel
theorem sourceP0L10013S12O0 : source (0,10013,12,0) = some P0L10013S12O0.box := by decide +kernel
theorem sourceP0L10013S13O0 : source (0,10013,13,0) = some P0L10013S13O0.box := by decide +kernel
theorem sourceP0L10013S14O0 : source (0,10013,14,0) = some P0L10013S14O0.box := by decide +kernel
theorem sourceP0L10013S15O0 : source (0,10013,15,0) = some P0L10013S15O0.box := by decide +kernel
theorem sourceP0L10013S16O0 : source (0,10013,16,0) = some P0L10013S16O0.box := by decide +kernel
theorem sourceP0L10013S17O0 : source (0,10013,17,0) = some P0L10013S17O0.box := by decide +kernel
theorem sourceP0L10013S18O0 : source (0,10013,18,0) = some P0L10013S18O0.box := by decide +kernel
theorem sourceP0L10013S20O0 : source (0,10013,20,0) = some P0L10013S20O0.box := by decide +kernel
theorem sourceP0L10013S21O0 : source (0,10013,21,0) = some P0L10013S21O0.box := by decide +kernel
theorem sourceP0L10013S22O0 : source (0,10013,22,0) = some P0L10013S22O0.box := by decide +kernel
theorem sourceP0L10013S25O0 : source (0,10013,25,0) = some P0L10013S25O0.box := by decide +kernel
theorem sourceP0L10013S27O0 : source (0,10013,27,0) = some P0L10013S27O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (0,10013,8,0) ∨ k = (0,10013,9,0) ∨ k = (0,10013,10,0) ∨ k = (0,10013,11,0) ∨ k = (0,10013,12,0) ∨ k = (0,10013,13,0) ∨ k = (0,10013,14,0) ∨ k = (0,10013,15,0) ∨ k = (0,10013,16,0) ∨ k = (0,10013,17,0) ∨ k = (0,10013,18,0) ∨ k = (0,10013,20,0) ∨ k = (0,10013,21,0) ∨ k = (0,10013,22,0) ∨ k = (0,10013,25,0) ∨ k = (0,10013,27,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0000.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P0L10013S8O0.box = b := Option.some.inj (sourceP0L10013S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0025.rowP0L10013S8O0 p w inside
  · subst k
    have same : P0L10013S9O0.box = b := Option.some.inj (sourceP0L10013S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0025.rowP0L10013S9O0 p w inside
  · subst k
    have same : P0L10013S10O0.box = b := Option.some.inj (sourceP0L10013S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0025.rowP0L10013S10O0 p w inside
  · subst k
    have same : P0L10013S11O0.box = b := Option.some.inj (sourceP0L10013S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0025.rowP0L10013S11O0 p w inside
  · subst k
    have same : P0L10013S12O0.box = b := Option.some.inj (sourceP0L10013S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0025.rowP0L10013S12O0 p w inside
  · subst k
    have same : P0L10013S13O0.box = b := Option.some.inj (sourceP0L10013S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0025.rowP0L10013S13O0 p w inside
  · subst k
    have same : P0L10013S14O0.box = b := Option.some.inj (sourceP0L10013S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0025.rowP0L10013S14O0 p w inside
  · subst k
    have same : P0L10013S15O0.box = b := Option.some.inj (sourceP0L10013S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0025.rowP0L10013S15O0 p w inside
  · subst k
    have same : P0L10013S16O0.box = b := Option.some.inj (sourceP0L10013S16O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0025.rowP0L10013S16O0 p w inside
  · subst k
    have same : P0L10013S17O0.box = b := Option.some.inj (sourceP0L10013S17O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0025.rowP0L10013S17O0 p w inside
  · subst k
    have same : P0L10013S18O0.box = b := Option.some.inj (sourceP0L10013S18O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0025.rowP0L10013S18O0 p w inside
  · subst k
    have same : P0L10013S20O0.box = b := Option.some.inj (sourceP0L10013S20O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0025.rowP0L10013S20O0 p w inside
  · subst k
    have same : P0L10013S21O0.box = b := Option.some.inj (sourceP0L10013S21O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0025.rowP0L10013S21O0 p w inside
  · subst k
    have same : P0L10013S22O0.box = b := Option.some.inj (sourceP0L10013S22O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0025.rowP0L10013S22O0 p w inside
  · subst k
    have same : P0L10013S25O0.box = b := Option.some.inj (sourceP0L10013S25O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0025.rowP0L10013S25O0 p w inside
  · subst k
    have same : P0L10013S27O0.box = b := Option.some.inj (sourceP0L10013S27O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0025.rowP0L10013S27O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0000Block0025
