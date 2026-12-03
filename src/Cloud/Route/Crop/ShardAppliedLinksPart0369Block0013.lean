import Cloud.Route.Crop.AppliedLinksPart0369Block0013
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0369Block0013
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((369,2614,1,0),P369L2614S1O0.box),((369,2614,2,0),P369L2614S2O0.box),((369,2614,3,0),P369L2614S3O0.box),((369,2614,7,0),P369L2614S7O0.box),((369,2616,0,0),P369L2616S0O0.box),((369,2618,0,0),P369L2618S0O0.box),((369,2618,1,0),P369L2618S1O0.box),((369,2619,0,0),P369L2619S0O0.box),((369,2619,1,0),P369L2619S1O0.box),((369,2620,0,0),P369L2620S0O0.box),((369,2621,0,0),P369L2621S0O0.box),((369,2622,0,0),P369L2622S0O0.box),((369,2624,2,0),P369L2624S2O0.box),((369,2635,5,0),P369L2635S5O0.box),((369,2635,6,0),P369L2635S6O0.box),((369,2635,7,0),P369L2635S7O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP369L2614S1O0 : source (369,2614,1,0) = some P369L2614S1O0.box := by decide +kernel
theorem sourceP369L2614S2O0 : source (369,2614,2,0) = some P369L2614S2O0.box := by decide +kernel
theorem sourceP369L2614S3O0 : source (369,2614,3,0) = some P369L2614S3O0.box := by decide +kernel
theorem sourceP369L2614S7O0 : source (369,2614,7,0) = some P369L2614S7O0.box := by decide +kernel
theorem sourceP369L2616S0O0 : source (369,2616,0,0) = some P369L2616S0O0.box := by decide +kernel
theorem sourceP369L2618S0O0 : source (369,2618,0,0) = some P369L2618S0O0.box := by decide +kernel
theorem sourceP369L2618S1O0 : source (369,2618,1,0) = some P369L2618S1O0.box := by decide +kernel
theorem sourceP369L2619S0O0 : source (369,2619,0,0) = some P369L2619S0O0.box := by decide +kernel
theorem sourceP369L2619S1O0 : source (369,2619,1,0) = some P369L2619S1O0.box := by decide +kernel
theorem sourceP369L2620S0O0 : source (369,2620,0,0) = some P369L2620S0O0.box := by decide +kernel
theorem sourceP369L2621S0O0 : source (369,2621,0,0) = some P369L2621S0O0.box := by decide +kernel
theorem sourceP369L2622S0O0 : source (369,2622,0,0) = some P369L2622S0O0.box := by decide +kernel
theorem sourceP369L2624S2O0 : source (369,2624,2,0) = some P369L2624S2O0.box := by decide +kernel
theorem sourceP369L2635S5O0 : source (369,2635,5,0) = some P369L2635S5O0.box := by decide +kernel
theorem sourceP369L2635S6O0 : source (369,2635,6,0) = some P369L2635S6O0.box := by decide +kernel
theorem sourceP369L2635S7O0 : source (369,2635,7,0) = some P369L2635S7O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (369,2614,1,0) ∨ k = (369,2614,2,0) ∨ k = (369,2614,3,0) ∨ k = (369,2614,7,0) ∨ k = (369,2616,0,0) ∨ k = (369,2618,0,0) ∨ k = (369,2618,1,0) ∨ k = (369,2619,0,0) ∨ k = (369,2619,1,0) ∨ k = (369,2620,0,0) ∨ k = (369,2621,0,0) ∨ k = (369,2622,0,0) ∨ k = (369,2624,2,0) ∨ k = (369,2635,5,0) ∨ k = (369,2635,6,0) ∨ k = (369,2635,7,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0369.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P369L2614S1O0.box = b := Option.some.inj (sourceP369L2614S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0013.rowP369L2614S1O0 p w inside
  · subst k
    have same : P369L2614S2O0.box = b := Option.some.inj (sourceP369L2614S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0013.rowP369L2614S2O0 p w inside
  · subst k
    have same : P369L2614S3O0.box = b := Option.some.inj (sourceP369L2614S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0013.rowP369L2614S3O0 p w inside
  · subst k
    have same : P369L2614S7O0.box = b := Option.some.inj (sourceP369L2614S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0013.rowP369L2614S7O0 p w inside
  · subst k
    have same : P369L2616S0O0.box = b := Option.some.inj (sourceP369L2616S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0013.rowP369L2616S0O0 p w inside
  · subst k
    have same : P369L2618S0O0.box = b := Option.some.inj (sourceP369L2618S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0013.rowP369L2618S0O0 p w inside
  · subst k
    have same : P369L2618S1O0.box = b := Option.some.inj (sourceP369L2618S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0013.rowP369L2618S1O0 p w inside
  · subst k
    have same : P369L2619S0O0.box = b := Option.some.inj (sourceP369L2619S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0013.rowP369L2619S0O0 p w inside
  · subst k
    have same : P369L2619S1O0.box = b := Option.some.inj (sourceP369L2619S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0013.rowP369L2619S1O0 p w inside
  · subst k
    have same : P369L2620S0O0.box = b := Option.some.inj (sourceP369L2620S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0013.rowP369L2620S0O0 p w inside
  · subst k
    have same : P369L2621S0O0.box = b := Option.some.inj (sourceP369L2621S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0013.rowP369L2621S0O0 p w inside
  · subst k
    have same : P369L2622S0O0.box = b := Option.some.inj (sourceP369L2622S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0013.rowP369L2622S0O0 p w inside
  · subst k
    have same : P369L2624S2O0.box = b := Option.some.inj (sourceP369L2624S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0013.rowP369L2624S2O0 p w inside
  · subst k
    have same : P369L2635S5O0.box = b := Option.some.inj (sourceP369L2635S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0013.rowP369L2635S5O0 p w inside
  · subst k
    have same : P369L2635S6O0.box = b := Option.some.inj (sourceP369L2635S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0013.rowP369L2635S6O0 p w inside
  · subst k
    have same : P369L2635S7O0.box = b := Option.some.inj (sourceP369L2635S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0013.rowP369L2635S7O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0369Block0013
