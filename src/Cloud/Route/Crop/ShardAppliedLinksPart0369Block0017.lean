import Cloud.Route.Crop.AppliedLinksPart0369Block0017
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0369Block0017
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((369,2707,5,0),P369L2707S5O0.box),((369,2707,6,0),P369L2707S6O0.box),((369,2708,0,0),P369L2708S0O0.box),((369,2708,1,0),P369L2708S1O0.box),((369,2708,2,0),P369L2708S2O0.box),((369,2708,3,0),P369L2708S3O0.box),((369,2708,6,0),P369L2708S6O0.box),((369,2713,4,0),P369L2713S4O0.box),((369,2713,5,0),P369L2713S5O0.box),((369,2713,6,0),P369L2713S6O0.box),((369,2720,0,0),P369L2720S0O0.box),((369,2720,1,0),P369L2720S1O0.box),((369,2720,2,0),P369L2720S2O0.box),((369,2720,3,0),P369L2720S3O0.box),((369,2720,4,0),P369L2720S4O0.box),((369,2720,5,0),P369L2720S5O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP369L2707S5O0 : source (369,2707,5,0) = some P369L2707S5O0.box := by decide +kernel
theorem sourceP369L2707S6O0 : source (369,2707,6,0) = some P369L2707S6O0.box := by decide +kernel
theorem sourceP369L2708S0O0 : source (369,2708,0,0) = some P369L2708S0O0.box := by decide +kernel
theorem sourceP369L2708S1O0 : source (369,2708,1,0) = some P369L2708S1O0.box := by decide +kernel
theorem sourceP369L2708S2O0 : source (369,2708,2,0) = some P369L2708S2O0.box := by decide +kernel
theorem sourceP369L2708S3O0 : source (369,2708,3,0) = some P369L2708S3O0.box := by decide +kernel
theorem sourceP369L2708S6O0 : source (369,2708,6,0) = some P369L2708S6O0.box := by decide +kernel
theorem sourceP369L2713S4O0 : source (369,2713,4,0) = some P369L2713S4O0.box := by decide +kernel
theorem sourceP369L2713S5O0 : source (369,2713,5,0) = some P369L2713S5O0.box := by decide +kernel
theorem sourceP369L2713S6O0 : source (369,2713,6,0) = some P369L2713S6O0.box := by decide +kernel
theorem sourceP369L2720S0O0 : source (369,2720,0,0) = some P369L2720S0O0.box := by decide +kernel
theorem sourceP369L2720S1O0 : source (369,2720,1,0) = some P369L2720S1O0.box := by decide +kernel
theorem sourceP369L2720S2O0 : source (369,2720,2,0) = some P369L2720S2O0.box := by decide +kernel
theorem sourceP369L2720S3O0 : source (369,2720,3,0) = some P369L2720S3O0.box := by decide +kernel
theorem sourceP369L2720S4O0 : source (369,2720,4,0) = some P369L2720S4O0.box := by decide +kernel
theorem sourceP369L2720S5O0 : source (369,2720,5,0) = some P369L2720S5O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (369,2707,5,0) ∨ k = (369,2707,6,0) ∨ k = (369,2708,0,0) ∨ k = (369,2708,1,0) ∨ k = (369,2708,2,0) ∨ k = (369,2708,3,0) ∨ k = (369,2708,6,0) ∨ k = (369,2713,4,0) ∨ k = (369,2713,5,0) ∨ k = (369,2713,6,0) ∨ k = (369,2720,0,0) ∨ k = (369,2720,1,0) ∨ k = (369,2720,2,0) ∨ k = (369,2720,3,0) ∨ k = (369,2720,4,0) ∨ k = (369,2720,5,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0369.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P369L2707S5O0.box = b := Option.some.inj (sourceP369L2707S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0017.rowP369L2707S5O0 p w inside
  · subst k
    have same : P369L2707S6O0.box = b := Option.some.inj (sourceP369L2707S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0017.rowP369L2707S6O0 p w inside
  · subst k
    have same : P369L2708S0O0.box = b := Option.some.inj (sourceP369L2708S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0017.rowP369L2708S0O0 p w inside
  · subst k
    have same : P369L2708S1O0.box = b := Option.some.inj (sourceP369L2708S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0017.rowP369L2708S1O0 p w inside
  · subst k
    have same : P369L2708S2O0.box = b := Option.some.inj (sourceP369L2708S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0017.rowP369L2708S2O0 p w inside
  · subst k
    have same : P369L2708S3O0.box = b := Option.some.inj (sourceP369L2708S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0017.rowP369L2708S3O0 p w inside
  · subst k
    have same : P369L2708S6O0.box = b := Option.some.inj (sourceP369L2708S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0017.rowP369L2708S6O0 p w inside
  · subst k
    have same : P369L2713S4O0.box = b := Option.some.inj (sourceP369L2713S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0017.rowP369L2713S4O0 p w inside
  · subst k
    have same : P369L2713S5O0.box = b := Option.some.inj (sourceP369L2713S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0017.rowP369L2713S5O0 p w inside
  · subst k
    have same : P369L2713S6O0.box = b := Option.some.inj (sourceP369L2713S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0017.rowP369L2713S6O0 p w inside
  · subst k
    have same : P369L2720S0O0.box = b := Option.some.inj (sourceP369L2720S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0017.rowP369L2720S0O0 p w inside
  · subst k
    have same : P369L2720S1O0.box = b := Option.some.inj (sourceP369L2720S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0017.rowP369L2720S1O0 p w inside
  · subst k
    have same : P369L2720S2O0.box = b := Option.some.inj (sourceP369L2720S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0017.rowP369L2720S2O0 p w inside
  · subst k
    have same : P369L2720S3O0.box = b := Option.some.inj (sourceP369L2720S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0017.rowP369L2720S3O0 p w inside
  · subst k
    have same : P369L2720S4O0.box = b := Option.some.inj (sourceP369L2720S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0017.rowP369L2720S4O0 p w inside
  · subst k
    have same : P369L2720S5O0.box = b := Option.some.inj (sourceP369L2720S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0017.rowP369L2720S5O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0369Block0017
