import Cloud.Route.Crop.AppliedLinksPart0369Block0015
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0369Block0015
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((369,2665,16,0),P369L2665S16O0.box),((369,2665,17,0),P369L2665S17O0.box),((369,2672,0,0),P369L2672S0O0.box),((369,2672,4,0),P369L2672S4O0.box),((369,2672,5,0),P369L2672S5O0.box),((369,2672,7,0),P369L2672S7O0.box),((369,2672,9,0),P369L2672S9O0.box),((369,2672,10,0),P369L2672S10O0.box),((369,2672,11,0),P369L2672S11O0.box),((369,2672,12,0),P369L2672S12O0.box),((369,2672,13,0),P369L2672S13O0.box),((369,2672,15,0),P369L2672S15O0.box),((369,2672,17,0),P369L2672S17O0.box),((369,2681,13,0),P369L2681S13O0.box),((369,2683,3,0),P369L2683S3O0.box),((369,2683,12,0),P369L2683S12O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP369L2665S16O0 : source (369,2665,16,0) = some P369L2665S16O0.box := by decide +kernel
theorem sourceP369L2665S17O0 : source (369,2665,17,0) = some P369L2665S17O0.box := by decide +kernel
theorem sourceP369L2672S0O0 : source (369,2672,0,0) = some P369L2672S0O0.box := by decide +kernel
theorem sourceP369L2672S4O0 : source (369,2672,4,0) = some P369L2672S4O0.box := by decide +kernel
theorem sourceP369L2672S5O0 : source (369,2672,5,0) = some P369L2672S5O0.box := by decide +kernel
theorem sourceP369L2672S7O0 : source (369,2672,7,0) = some P369L2672S7O0.box := by decide +kernel
theorem sourceP369L2672S9O0 : source (369,2672,9,0) = some P369L2672S9O0.box := by decide +kernel
theorem sourceP369L2672S10O0 : source (369,2672,10,0) = some P369L2672S10O0.box := by decide +kernel
theorem sourceP369L2672S11O0 : source (369,2672,11,0) = some P369L2672S11O0.box := by decide +kernel
theorem sourceP369L2672S12O0 : source (369,2672,12,0) = some P369L2672S12O0.box := by decide +kernel
theorem sourceP369L2672S13O0 : source (369,2672,13,0) = some P369L2672S13O0.box := by decide +kernel
theorem sourceP369L2672S15O0 : source (369,2672,15,0) = some P369L2672S15O0.box := by decide +kernel
theorem sourceP369L2672S17O0 : source (369,2672,17,0) = some P369L2672S17O0.box := by decide +kernel
theorem sourceP369L2681S13O0 : source (369,2681,13,0) = some P369L2681S13O0.box := by decide +kernel
theorem sourceP369L2683S3O0 : source (369,2683,3,0) = some P369L2683S3O0.box := by decide +kernel
theorem sourceP369L2683S12O0 : source (369,2683,12,0) = some P369L2683S12O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (369,2665,16,0) ∨ k = (369,2665,17,0) ∨ k = (369,2672,0,0) ∨ k = (369,2672,4,0) ∨ k = (369,2672,5,0) ∨ k = (369,2672,7,0) ∨ k = (369,2672,9,0) ∨ k = (369,2672,10,0) ∨ k = (369,2672,11,0) ∨ k = (369,2672,12,0) ∨ k = (369,2672,13,0) ∨ k = (369,2672,15,0) ∨ k = (369,2672,17,0) ∨ k = (369,2681,13,0) ∨ k = (369,2683,3,0) ∨ k = (369,2683,12,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0369.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P369L2665S16O0.box = b := Option.some.inj (sourceP369L2665S16O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0015.rowP369L2665S16O0 p w inside
  · subst k
    have same : P369L2665S17O0.box = b := Option.some.inj (sourceP369L2665S17O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0015.rowP369L2665S17O0 p w inside
  · subst k
    have same : P369L2672S0O0.box = b := Option.some.inj (sourceP369L2672S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0015.rowP369L2672S0O0 p w inside
  · subst k
    have same : P369L2672S4O0.box = b := Option.some.inj (sourceP369L2672S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0015.rowP369L2672S4O0 p w inside
  · subst k
    have same : P369L2672S5O0.box = b := Option.some.inj (sourceP369L2672S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0015.rowP369L2672S5O0 p w inside
  · subst k
    have same : P369L2672S7O0.box = b := Option.some.inj (sourceP369L2672S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0015.rowP369L2672S7O0 p w inside
  · subst k
    have same : P369L2672S9O0.box = b := Option.some.inj (sourceP369L2672S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0015.rowP369L2672S9O0 p w inside
  · subst k
    have same : P369L2672S10O0.box = b := Option.some.inj (sourceP369L2672S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0015.rowP369L2672S10O0 p w inside
  · subst k
    have same : P369L2672S11O0.box = b := Option.some.inj (sourceP369L2672S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0015.rowP369L2672S11O0 p w inside
  · subst k
    have same : P369L2672S12O0.box = b := Option.some.inj (sourceP369L2672S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0015.rowP369L2672S12O0 p w inside
  · subst k
    have same : P369L2672S13O0.box = b := Option.some.inj (sourceP369L2672S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0015.rowP369L2672S13O0 p w inside
  · subst k
    have same : P369L2672S15O0.box = b := Option.some.inj (sourceP369L2672S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0015.rowP369L2672S15O0 p w inside
  · subst k
    have same : P369L2672S17O0.box = b := Option.some.inj (sourceP369L2672S17O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0015.rowP369L2672S17O0 p w inside
  · subst k
    have same : P369L2681S13O0.box = b := Option.some.inj (sourceP369L2681S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0015.rowP369L2681S13O0 p w inside
  · subst k
    have same : P369L2683S3O0.box = b := Option.some.inj (sourceP369L2683S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0015.rowP369L2683S3O0 p w inside
  · subst k
    have same : P369L2683S12O0.box = b := Option.some.inj (sourceP369L2683S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0015.rowP369L2683S12O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0369Block0015
