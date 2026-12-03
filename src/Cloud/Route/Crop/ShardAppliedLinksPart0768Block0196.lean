import Cloud.Route.Crop.AppliedLinksPart0768Block0196
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0196
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,29322,11,0),P768L29322S11O0.box),((768,29322,15,0),P768L29322S15O0.box),((768,29322,16,0),P768L29322S16O0.box),((768,29337,1,0),P768L29337S1O0.box),((768,29337,5,0),P768L29337S5O0.box),((768,29337,6,0),P768L29337S6O0.box),((768,29337,9,0),P768L29337S9O0.box),((768,29338,10,0),P768L29338S10O0.box),((768,29345,4,0),P768L29345S4O0.box),((768,29345,8,0),P768L29345S8O0.box),((768,29355,1,0),P768L29355S1O0.box),((768,29355,13,0),P768L29355S13O0.box),((768,29355,14,0),P768L29355S14O0.box),((768,29356,2,0),P768L29356S2O0.box),((768,29356,13,0),P768L29356S13O0.box),((768,29356,14,0),P768L29356S14O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L29322S11O0 : source (768,29322,11,0) = some P768L29322S11O0.box := by decide +kernel
theorem sourceP768L29322S15O0 : source (768,29322,15,0) = some P768L29322S15O0.box := by decide +kernel
theorem sourceP768L29322S16O0 : source (768,29322,16,0) = some P768L29322S16O0.box := by decide +kernel
theorem sourceP768L29337S1O0 : source (768,29337,1,0) = some P768L29337S1O0.box := by decide +kernel
theorem sourceP768L29337S5O0 : source (768,29337,5,0) = some P768L29337S5O0.box := by decide +kernel
theorem sourceP768L29337S6O0 : source (768,29337,6,0) = some P768L29337S6O0.box := by decide +kernel
theorem sourceP768L29337S9O0 : source (768,29337,9,0) = some P768L29337S9O0.box := by decide +kernel
theorem sourceP768L29338S10O0 : source (768,29338,10,0) = some P768L29338S10O0.box := by decide +kernel
theorem sourceP768L29345S4O0 : source (768,29345,4,0) = some P768L29345S4O0.box := by decide +kernel
theorem sourceP768L29345S8O0 : source (768,29345,8,0) = some P768L29345S8O0.box := by decide +kernel
theorem sourceP768L29355S1O0 : source (768,29355,1,0) = some P768L29355S1O0.box := by decide +kernel
theorem sourceP768L29355S13O0 : source (768,29355,13,0) = some P768L29355S13O0.box := by decide +kernel
theorem sourceP768L29355S14O0 : source (768,29355,14,0) = some P768L29355S14O0.box := by decide +kernel
theorem sourceP768L29356S2O0 : source (768,29356,2,0) = some P768L29356S2O0.box := by decide +kernel
theorem sourceP768L29356S13O0 : source (768,29356,13,0) = some P768L29356S13O0.box := by decide +kernel
theorem sourceP768L29356S14O0 : source (768,29356,14,0) = some P768L29356S14O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,29322,11,0) ∨ k = (768,29322,15,0) ∨ k = (768,29322,16,0) ∨ k = (768,29337,1,0) ∨ k = (768,29337,5,0) ∨ k = (768,29337,6,0) ∨ k = (768,29337,9,0) ∨ k = (768,29338,10,0) ∨ k = (768,29345,4,0) ∨ k = (768,29345,8,0) ∨ k = (768,29355,1,0) ∨ k = (768,29355,13,0) ∨ k = (768,29355,14,0) ∨ k = (768,29356,2,0) ∨ k = (768,29356,13,0) ∨ k = (768,29356,14,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L29322S11O0.box = b := Option.some.inj (sourceP768L29322S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0196.rowP768L29322S11O0 p w inside
  · subst k
    have same : P768L29322S15O0.box = b := Option.some.inj (sourceP768L29322S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0196.rowP768L29322S15O0 p w inside
  · subst k
    have same : P768L29322S16O0.box = b := Option.some.inj (sourceP768L29322S16O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0196.rowP768L29322S16O0 p w inside
  · subst k
    have same : P768L29337S1O0.box = b := Option.some.inj (sourceP768L29337S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0196.rowP768L29337S1O0 p w inside
  · subst k
    have same : P768L29337S5O0.box = b := Option.some.inj (sourceP768L29337S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0196.rowP768L29337S5O0 p w inside
  · subst k
    have same : P768L29337S6O0.box = b := Option.some.inj (sourceP768L29337S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0196.rowP768L29337S6O0 p w inside
  · subst k
    have same : P768L29337S9O0.box = b := Option.some.inj (sourceP768L29337S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0196.rowP768L29337S9O0 p w inside
  · subst k
    have same : P768L29338S10O0.box = b := Option.some.inj (sourceP768L29338S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0196.rowP768L29338S10O0 p w inside
  · subst k
    have same : P768L29345S4O0.box = b := Option.some.inj (sourceP768L29345S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0196.rowP768L29345S4O0 p w inside
  · subst k
    have same : P768L29345S8O0.box = b := Option.some.inj (sourceP768L29345S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0196.rowP768L29345S8O0 p w inside
  · subst k
    have same : P768L29355S1O0.box = b := Option.some.inj (sourceP768L29355S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0196.rowP768L29355S1O0 p w inside
  · subst k
    have same : P768L29355S13O0.box = b := Option.some.inj (sourceP768L29355S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0196.rowP768L29355S13O0 p w inside
  · subst k
    have same : P768L29355S14O0.box = b := Option.some.inj (sourceP768L29355S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0196.rowP768L29355S14O0 p w inside
  · subst k
    have same : P768L29356S2O0.box = b := Option.some.inj (sourceP768L29356S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0196.rowP768L29356S2O0 p w inside
  · subst k
    have same : P768L29356S13O0.box = b := Option.some.inj (sourceP768L29356S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0196.rowP768L29356S13O0 p w inside
  · subst k
    have same : P768L29356S14O0.box = b := Option.some.inj (sourceP768L29356S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0196.rowP768L29356S14O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0196
