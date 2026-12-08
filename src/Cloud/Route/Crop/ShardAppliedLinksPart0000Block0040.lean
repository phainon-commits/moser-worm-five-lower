import Cloud.Route.Crop.AppliedLinksPart0000Block0040
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0000Block0040
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((0,11807,5,0),P0L11807S5O0.box),((0,11807,6,0),P0L11807S6O0.box),((0,11807,7,0),P0L11807S7O0.box),((0,11807,8,0),P0L11807S8O0.box),((0,11807,9,0),P0L11807S9O0.box),((0,11807,10,0),P0L11807S10O0.box),((0,11807,11,0),P0L11807S11O0.box),((0,11807,12,0),P0L11807S12O0.box),((0,11807,13,0),P0L11807S13O0.box),((0,11807,14,0),P0L11807S14O0.box),((0,11807,15,0),P0L11807S15O0.box),((0,11807,16,0),P0L11807S16O0.box),((0,11807,17,0),P0L11807S17O0.box),((0,11807,18,0),P0L11807S18O0.box),((0,11807,19,0),P0L11807S19O0.box),((0,11807,20,0),P0L11807S20O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP0L11807S5O0 : source (0,11807,5,0) = some P0L11807S5O0.box := by decide +kernel
theorem sourceP0L11807S6O0 : source (0,11807,6,0) = some P0L11807S6O0.box := by decide +kernel
theorem sourceP0L11807S7O0 : source (0,11807,7,0) = some P0L11807S7O0.box := by decide +kernel
theorem sourceP0L11807S8O0 : source (0,11807,8,0) = some P0L11807S8O0.box := by decide +kernel
theorem sourceP0L11807S9O0 : source (0,11807,9,0) = some P0L11807S9O0.box := by decide +kernel
theorem sourceP0L11807S10O0 : source (0,11807,10,0) = some P0L11807S10O0.box := by decide +kernel
theorem sourceP0L11807S11O0 : source (0,11807,11,0) = some P0L11807S11O0.box := by decide +kernel
theorem sourceP0L11807S12O0 : source (0,11807,12,0) = some P0L11807S12O0.box := by decide +kernel
theorem sourceP0L11807S13O0 : source (0,11807,13,0) = some P0L11807S13O0.box := by decide +kernel
theorem sourceP0L11807S14O0 : source (0,11807,14,0) = some P0L11807S14O0.box := by decide +kernel
theorem sourceP0L11807S15O0 : source (0,11807,15,0) = some P0L11807S15O0.box := by decide +kernel
theorem sourceP0L11807S16O0 : source (0,11807,16,0) = some P0L11807S16O0.box := by decide +kernel
theorem sourceP0L11807S17O0 : source (0,11807,17,0) = some P0L11807S17O0.box := by decide +kernel
theorem sourceP0L11807S18O0 : source (0,11807,18,0) = some P0L11807S18O0.box := by decide +kernel
theorem sourceP0L11807S19O0 : source (0,11807,19,0) = some P0L11807S19O0.box := by decide +kernel
theorem sourceP0L11807S20O0 : source (0,11807,20,0) = some P0L11807S20O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (0,11807,5,0) ∨ k = (0,11807,6,0) ∨ k = (0,11807,7,0) ∨ k = (0,11807,8,0) ∨ k = (0,11807,9,0) ∨ k = (0,11807,10,0) ∨ k = (0,11807,11,0) ∨ k = (0,11807,12,0) ∨ k = (0,11807,13,0) ∨ k = (0,11807,14,0) ∨ k = (0,11807,15,0) ∨ k = (0,11807,16,0) ∨ k = (0,11807,17,0) ∨ k = (0,11807,18,0) ∨ k = (0,11807,19,0) ∨ k = (0,11807,20,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0000.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P0L11807S5O0.box = b := Option.some.inj (sourceP0L11807S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0040.rowP0L11807S5O0 p w inside
  · subst k
    have same : P0L11807S6O0.box = b := Option.some.inj (sourceP0L11807S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0040.rowP0L11807S6O0 p w inside
  · subst k
    have same : P0L11807S7O0.box = b := Option.some.inj (sourceP0L11807S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0040.rowP0L11807S7O0 p w inside
  · subst k
    have same : P0L11807S8O0.box = b := Option.some.inj (sourceP0L11807S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0040.rowP0L11807S8O0 p w inside
  · subst k
    have same : P0L11807S9O0.box = b := Option.some.inj (sourceP0L11807S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0040.rowP0L11807S9O0 p w inside
  · subst k
    have same : P0L11807S10O0.box = b := Option.some.inj (sourceP0L11807S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0040.rowP0L11807S10O0 p w inside
  · subst k
    have same : P0L11807S11O0.box = b := Option.some.inj (sourceP0L11807S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0040.rowP0L11807S11O0 p w inside
  · subst k
    have same : P0L11807S12O0.box = b := Option.some.inj (sourceP0L11807S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0040.rowP0L11807S12O0 p w inside
  · subst k
    have same : P0L11807S13O0.box = b := Option.some.inj (sourceP0L11807S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0040.rowP0L11807S13O0 p w inside
  · subst k
    have same : P0L11807S14O0.box = b := Option.some.inj (sourceP0L11807S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0040.rowP0L11807S14O0 p w inside
  · subst k
    have same : P0L11807S15O0.box = b := Option.some.inj (sourceP0L11807S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0040.rowP0L11807S15O0 p w inside
  · subst k
    have same : P0L11807S16O0.box = b := Option.some.inj (sourceP0L11807S16O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0040.rowP0L11807S16O0 p w inside
  · subst k
    have same : P0L11807S17O0.box = b := Option.some.inj (sourceP0L11807S17O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0040.rowP0L11807S17O0 p w inside
  · subst k
    have same : P0L11807S18O0.box = b := Option.some.inj (sourceP0L11807S18O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0040.rowP0L11807S18O0 p w inside
  · subst k
    have same : P0L11807S19O0.box = b := Option.some.inj (sourceP0L11807S19O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0040.rowP0L11807S19O0 p w inside
  · subst k
    have same : P0L11807S20O0.box = b := Option.some.inj (sourceP0L11807S20O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0040.rowP0L11807S20O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0000Block0040
