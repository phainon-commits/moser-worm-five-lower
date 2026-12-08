import Cloud.Route.Crop.AppliedLinksPart0369Block0014
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0369Block0014
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((369,2635,9,0),P369L2635S9O0.box),((369,2635,10,0),P369L2635S10O0.box),((369,2655,3,0),P369L2655S3O0.box),((369,2655,19,0),P369L2655S19O0.box),((369,2655,20,0),P369L2655S20O0.box),((369,2657,3,0),P369L2657S3O0.box),((369,2657,4,0),P369L2657S4O0.box),((369,2657,7,0),P369L2657S7O0.box),((369,2657,20,0),P369L2657S20O0.box),((369,2657,21,0),P369L2657S21O0.box),((369,2657,23,0),P369L2657S23O0.box),((369,2665,7,0),P369L2665S7O0.box),((369,2665,8,0),P369L2665S8O0.box),((369,2665,9,0),P369L2665S9O0.box),((369,2665,10,0),P369L2665S10O0.box),((369,2665,15,0),P369L2665S15O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP369L2635S9O0 : source (369,2635,9,0) = some P369L2635S9O0.box := by decide +kernel
theorem sourceP369L2635S10O0 : source (369,2635,10,0) = some P369L2635S10O0.box := by decide +kernel
theorem sourceP369L2655S3O0 : source (369,2655,3,0) = some P369L2655S3O0.box := by decide +kernel
theorem sourceP369L2655S19O0 : source (369,2655,19,0) = some P369L2655S19O0.box := by decide +kernel
theorem sourceP369L2655S20O0 : source (369,2655,20,0) = some P369L2655S20O0.box := by decide +kernel
theorem sourceP369L2657S3O0 : source (369,2657,3,0) = some P369L2657S3O0.box := by decide +kernel
theorem sourceP369L2657S4O0 : source (369,2657,4,0) = some P369L2657S4O0.box := by decide +kernel
theorem sourceP369L2657S7O0 : source (369,2657,7,0) = some P369L2657S7O0.box := by decide +kernel
theorem sourceP369L2657S20O0 : source (369,2657,20,0) = some P369L2657S20O0.box := by decide +kernel
theorem sourceP369L2657S21O0 : source (369,2657,21,0) = some P369L2657S21O0.box := by decide +kernel
theorem sourceP369L2657S23O0 : source (369,2657,23,0) = some P369L2657S23O0.box := by decide +kernel
theorem sourceP369L2665S7O0 : source (369,2665,7,0) = some P369L2665S7O0.box := by decide +kernel
theorem sourceP369L2665S8O0 : source (369,2665,8,0) = some P369L2665S8O0.box := by decide +kernel
theorem sourceP369L2665S9O0 : source (369,2665,9,0) = some P369L2665S9O0.box := by decide +kernel
theorem sourceP369L2665S10O0 : source (369,2665,10,0) = some P369L2665S10O0.box := by decide +kernel
theorem sourceP369L2665S15O0 : source (369,2665,15,0) = some P369L2665S15O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (369,2635,9,0) ∨ k = (369,2635,10,0) ∨ k = (369,2655,3,0) ∨ k = (369,2655,19,0) ∨ k = (369,2655,20,0) ∨ k = (369,2657,3,0) ∨ k = (369,2657,4,0) ∨ k = (369,2657,7,0) ∨ k = (369,2657,20,0) ∨ k = (369,2657,21,0) ∨ k = (369,2657,23,0) ∨ k = (369,2665,7,0) ∨ k = (369,2665,8,0) ∨ k = (369,2665,9,0) ∨ k = (369,2665,10,0) ∨ k = (369,2665,15,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0369.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P369L2635S9O0.box = b := Option.some.inj (sourceP369L2635S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0014.rowP369L2635S9O0 p w inside
  · subst k
    have same : P369L2635S10O0.box = b := Option.some.inj (sourceP369L2635S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0014.rowP369L2635S10O0 p w inside
  · subst k
    have same : P369L2655S3O0.box = b := Option.some.inj (sourceP369L2655S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0014.rowP369L2655S3O0 p w inside
  · subst k
    have same : P369L2655S19O0.box = b := Option.some.inj (sourceP369L2655S19O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0014.rowP369L2655S19O0 p w inside
  · subst k
    have same : P369L2655S20O0.box = b := Option.some.inj (sourceP369L2655S20O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0014.rowP369L2655S20O0 p w inside
  · subst k
    have same : P369L2657S3O0.box = b := Option.some.inj (sourceP369L2657S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0014.rowP369L2657S3O0 p w inside
  · subst k
    have same : P369L2657S4O0.box = b := Option.some.inj (sourceP369L2657S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0014.rowP369L2657S4O0 p w inside
  · subst k
    have same : P369L2657S7O0.box = b := Option.some.inj (sourceP369L2657S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0014.rowP369L2657S7O0 p w inside
  · subst k
    have same : P369L2657S20O0.box = b := Option.some.inj (sourceP369L2657S20O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0014.rowP369L2657S20O0 p w inside
  · subst k
    have same : P369L2657S21O0.box = b := Option.some.inj (sourceP369L2657S21O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0014.rowP369L2657S21O0 p w inside
  · subst k
    have same : P369L2657S23O0.box = b := Option.some.inj (sourceP369L2657S23O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0014.rowP369L2657S23O0 p w inside
  · subst k
    have same : P369L2665S7O0.box = b := Option.some.inj (sourceP369L2665S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0014.rowP369L2665S7O0 p w inside
  · subst k
    have same : P369L2665S8O0.box = b := Option.some.inj (sourceP369L2665S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0014.rowP369L2665S8O0 p w inside
  · subst k
    have same : P369L2665S9O0.box = b := Option.some.inj (sourceP369L2665S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0014.rowP369L2665S9O0 p w inside
  · subst k
    have same : P369L2665S10O0.box = b := Option.some.inj (sourceP369L2665S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0014.rowP369L2665S10O0 p w inside
  · subst k
    have same : P369L2665S15O0.box = b := Option.some.inj (sourceP369L2665S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0014.rowP369L2665S15O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0369Block0014
