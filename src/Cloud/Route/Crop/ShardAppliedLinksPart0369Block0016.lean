import Cloud.Route.Crop.AppliedLinksPart0369Block0016
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0369Block0016
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((369,2692,0,0),P369L2692S0O0.box),((369,2692,1,0),P369L2692S1O0.box),((369,2692,2,0),P369L2692S2O0.box),((369,2692,3,0),P369L2692S3O0.box),((369,2692,4,0),P369L2692S4O0.box),((369,2694,0,0),P369L2694S0O0.box),((369,2694,1,0),P369L2694S1O0.box),((369,2694,2,0),P369L2694S2O0.box),((369,2694,3,0),P369L2694S3O0.box),((369,2694,4,0),P369L2694S4O0.box),((369,2694,5,0),P369L2694S5O0.box),((369,2694,6,0),P369L2694S6O0.box),((369,2694,10,0),P369L2694S10O0.box),((369,2694,11,0),P369L2694S11O0.box),((369,2705,2,0),P369L2705S2O0.box),((369,2707,2,0),P369L2707S2O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP369L2692S0O0 : source (369,2692,0,0) = some P369L2692S0O0.box := by decide +kernel
theorem sourceP369L2692S1O0 : source (369,2692,1,0) = some P369L2692S1O0.box := by decide +kernel
theorem sourceP369L2692S2O0 : source (369,2692,2,0) = some P369L2692S2O0.box := by decide +kernel
theorem sourceP369L2692S3O0 : source (369,2692,3,0) = some P369L2692S3O0.box := by decide +kernel
theorem sourceP369L2692S4O0 : source (369,2692,4,0) = some P369L2692S4O0.box := by decide +kernel
theorem sourceP369L2694S0O0 : source (369,2694,0,0) = some P369L2694S0O0.box := by decide +kernel
theorem sourceP369L2694S1O0 : source (369,2694,1,0) = some P369L2694S1O0.box := by decide +kernel
theorem sourceP369L2694S2O0 : source (369,2694,2,0) = some P369L2694S2O0.box := by decide +kernel
theorem sourceP369L2694S3O0 : source (369,2694,3,0) = some P369L2694S3O0.box := by decide +kernel
theorem sourceP369L2694S4O0 : source (369,2694,4,0) = some P369L2694S4O0.box := by decide +kernel
theorem sourceP369L2694S5O0 : source (369,2694,5,0) = some P369L2694S5O0.box := by decide +kernel
theorem sourceP369L2694S6O0 : source (369,2694,6,0) = some P369L2694S6O0.box := by decide +kernel
theorem sourceP369L2694S10O0 : source (369,2694,10,0) = some P369L2694S10O0.box := by decide +kernel
theorem sourceP369L2694S11O0 : source (369,2694,11,0) = some P369L2694S11O0.box := by decide +kernel
theorem sourceP369L2705S2O0 : source (369,2705,2,0) = some P369L2705S2O0.box := by decide +kernel
theorem sourceP369L2707S2O0 : source (369,2707,2,0) = some P369L2707S2O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (369,2692,0,0) ∨ k = (369,2692,1,0) ∨ k = (369,2692,2,0) ∨ k = (369,2692,3,0) ∨ k = (369,2692,4,0) ∨ k = (369,2694,0,0) ∨ k = (369,2694,1,0) ∨ k = (369,2694,2,0) ∨ k = (369,2694,3,0) ∨ k = (369,2694,4,0) ∨ k = (369,2694,5,0) ∨ k = (369,2694,6,0) ∨ k = (369,2694,10,0) ∨ k = (369,2694,11,0) ∨ k = (369,2705,2,0) ∨ k = (369,2707,2,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0369.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P369L2692S0O0.box = b := Option.some.inj (sourceP369L2692S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0016.rowP369L2692S0O0 p w inside
  · subst k
    have same : P369L2692S1O0.box = b := Option.some.inj (sourceP369L2692S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0016.rowP369L2692S1O0 p w inside
  · subst k
    have same : P369L2692S2O0.box = b := Option.some.inj (sourceP369L2692S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0016.rowP369L2692S2O0 p w inside
  · subst k
    have same : P369L2692S3O0.box = b := Option.some.inj (sourceP369L2692S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0016.rowP369L2692S3O0 p w inside
  · subst k
    have same : P369L2692S4O0.box = b := Option.some.inj (sourceP369L2692S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0016.rowP369L2692S4O0 p w inside
  · subst k
    have same : P369L2694S0O0.box = b := Option.some.inj (sourceP369L2694S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0016.rowP369L2694S0O0 p w inside
  · subst k
    have same : P369L2694S1O0.box = b := Option.some.inj (sourceP369L2694S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0016.rowP369L2694S1O0 p w inside
  · subst k
    have same : P369L2694S2O0.box = b := Option.some.inj (sourceP369L2694S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0016.rowP369L2694S2O0 p w inside
  · subst k
    have same : P369L2694S3O0.box = b := Option.some.inj (sourceP369L2694S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0016.rowP369L2694S3O0 p w inside
  · subst k
    have same : P369L2694S4O0.box = b := Option.some.inj (sourceP369L2694S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0016.rowP369L2694S4O0 p w inside
  · subst k
    have same : P369L2694S5O0.box = b := Option.some.inj (sourceP369L2694S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0016.rowP369L2694S5O0 p w inside
  · subst k
    have same : P369L2694S6O0.box = b := Option.some.inj (sourceP369L2694S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0016.rowP369L2694S6O0 p w inside
  · subst k
    have same : P369L2694S10O0.box = b := Option.some.inj (sourceP369L2694S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0016.rowP369L2694S10O0 p w inside
  · subst k
    have same : P369L2694S11O0.box = b := Option.some.inj (sourceP369L2694S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0016.rowP369L2694S11O0 p w inside
  · subst k
    have same : P369L2705S2O0.box = b := Option.some.inj (sourceP369L2705S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0016.rowP369L2705S2O0 p w inside
  · subst k
    have same : P369L2707S2O0.box = b := Option.some.inj (sourceP369L2707S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0016.rowP369L2707S2O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0369Block0016
