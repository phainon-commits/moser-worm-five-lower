import Cloud.Route.Crop.AppliedLinksPart0131Block0008
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0131Block0008
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((131,2385,5,0),P131L2385S5O0.box),((131,2385,6,0),P131L2385S6O0.box),((131,2385,8,0),P131L2385S8O0.box),((131,2385,9,0),P131L2385S9O0.box),((131,2385,10,0),P131L2385S10O0.box),((131,2385,11,0),P131L2385S11O0.box),((131,2385,12,0),P131L2385S12O0.box),((131,2385,13,0),P131L2385S13O0.box),((131,2385,14,0),P131L2385S14O0.box),((131,2385,15,0),P131L2385S15O0.box),((131,2385,16,0),P131L2385S16O0.box),((131,2385,17,0),P131L2385S17O0.box),((131,2385,20,0),P131L2385S20O0.box),((131,2385,22,0),P131L2385S22O0.box),((131,2385,23,0),P131L2385S23O0.box),((131,2385,24,0),P131L2385S24O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP131L2385S5O0 : source (131,2385,5,0) = some P131L2385S5O0.box := by decide +kernel
theorem sourceP131L2385S6O0 : source (131,2385,6,0) = some P131L2385S6O0.box := by decide +kernel
theorem sourceP131L2385S8O0 : source (131,2385,8,0) = some P131L2385S8O0.box := by decide +kernel
theorem sourceP131L2385S9O0 : source (131,2385,9,0) = some P131L2385S9O0.box := by decide +kernel
theorem sourceP131L2385S10O0 : source (131,2385,10,0) = some P131L2385S10O0.box := by decide +kernel
theorem sourceP131L2385S11O0 : source (131,2385,11,0) = some P131L2385S11O0.box := by decide +kernel
theorem sourceP131L2385S12O0 : source (131,2385,12,0) = some P131L2385S12O0.box := by decide +kernel
theorem sourceP131L2385S13O0 : source (131,2385,13,0) = some P131L2385S13O0.box := by decide +kernel
theorem sourceP131L2385S14O0 : source (131,2385,14,0) = some P131L2385S14O0.box := by decide +kernel
theorem sourceP131L2385S15O0 : source (131,2385,15,0) = some P131L2385S15O0.box := by decide +kernel
theorem sourceP131L2385S16O0 : source (131,2385,16,0) = some P131L2385S16O0.box := by decide +kernel
theorem sourceP131L2385S17O0 : source (131,2385,17,0) = some P131L2385S17O0.box := by decide +kernel
theorem sourceP131L2385S20O0 : source (131,2385,20,0) = some P131L2385S20O0.box := by decide +kernel
theorem sourceP131L2385S22O0 : source (131,2385,22,0) = some P131L2385S22O0.box := by decide +kernel
theorem sourceP131L2385S23O0 : source (131,2385,23,0) = some P131L2385S23O0.box := by decide +kernel
theorem sourceP131L2385S24O0 : source (131,2385,24,0) = some P131L2385S24O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (131,2385,5,0) ∨ k = (131,2385,6,0) ∨ k = (131,2385,8,0) ∨ k = (131,2385,9,0) ∨ k = (131,2385,10,0) ∨ k = (131,2385,11,0) ∨ k = (131,2385,12,0) ∨ k = (131,2385,13,0) ∨ k = (131,2385,14,0) ∨ k = (131,2385,15,0) ∨ k = (131,2385,16,0) ∨ k = (131,2385,17,0) ∨ k = (131,2385,20,0) ∨ k = (131,2385,22,0) ∨ k = (131,2385,23,0) ∨ k = (131,2385,24,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0131.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P131L2385S5O0.box = b := Option.some.inj (sourceP131L2385S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0131Block0008.rowP131L2385S5O0 p w inside
  · subst k
    have same : P131L2385S6O0.box = b := Option.some.inj (sourceP131L2385S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0131Block0008.rowP131L2385S6O0 p w inside
  · subst k
    have same : P131L2385S8O0.box = b := Option.some.inj (sourceP131L2385S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0131Block0008.rowP131L2385S8O0 p w inside
  · subst k
    have same : P131L2385S9O0.box = b := Option.some.inj (sourceP131L2385S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0131Block0008.rowP131L2385S9O0 p w inside
  · subst k
    have same : P131L2385S10O0.box = b := Option.some.inj (sourceP131L2385S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0131Block0008.rowP131L2385S10O0 p w inside
  · subst k
    have same : P131L2385S11O0.box = b := Option.some.inj (sourceP131L2385S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0131Block0008.rowP131L2385S11O0 p w inside
  · subst k
    have same : P131L2385S12O0.box = b := Option.some.inj (sourceP131L2385S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0131Block0008.rowP131L2385S12O0 p w inside
  · subst k
    have same : P131L2385S13O0.box = b := Option.some.inj (sourceP131L2385S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0131Block0008.rowP131L2385S13O0 p w inside
  · subst k
    have same : P131L2385S14O0.box = b := Option.some.inj (sourceP131L2385S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0131Block0008.rowP131L2385S14O0 p w inside
  · subst k
    have same : P131L2385S15O0.box = b := Option.some.inj (sourceP131L2385S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0131Block0008.rowP131L2385S15O0 p w inside
  · subst k
    have same : P131L2385S16O0.box = b := Option.some.inj (sourceP131L2385S16O0.symm.trans found)
    subst b
    exact AppliedLinksPart0131Block0008.rowP131L2385S16O0 p w inside
  · subst k
    have same : P131L2385S17O0.box = b := Option.some.inj (sourceP131L2385S17O0.symm.trans found)
    subst b
    exact AppliedLinksPart0131Block0008.rowP131L2385S17O0 p w inside
  · subst k
    have same : P131L2385S20O0.box = b := Option.some.inj (sourceP131L2385S20O0.symm.trans found)
    subst b
    exact AppliedLinksPart0131Block0008.rowP131L2385S20O0 p w inside
  · subst k
    have same : P131L2385S22O0.box = b := Option.some.inj (sourceP131L2385S22O0.symm.trans found)
    subst b
    exact AppliedLinksPart0131Block0008.rowP131L2385S22O0 p w inside
  · subst k
    have same : P131L2385S23O0.box = b := Option.some.inj (sourceP131L2385S23O0.symm.trans found)
    subst b
    exact AppliedLinksPart0131Block0008.rowP131L2385S23O0 p w inside
  · subst k
    have same : P131L2385S24O0.box = b := Option.some.inj (sourceP131L2385S24O0.symm.trans found)
    subst b
    exact AppliedLinksPart0131Block0008.rowP131L2385S24O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0131Block0008
