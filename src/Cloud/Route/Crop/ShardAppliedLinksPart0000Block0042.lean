import Cloud.Route.Crop.AppliedLinksPart0000Block0042
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0000Block0042
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((0,11816,2,0),P0L11816S2O0.box),((0,11816,3,0),P0L11816S3O0.box),((0,11816,4,0),P0L11816S4O0.box),((0,11816,5,0),P0L11816S5O0.box),((0,11816,6,0),P0L11816S6O0.box),((0,11816,7,0),P0L11816S7O0.box),((0,11816,8,0),P0L11816S8O0.box),((0,11818,0,0),P0L11818S0O0.box),((0,11818,2,0),P0L11818S2O0.box),((0,11818,3,0),P0L11818S3O0.box),((0,11818,4,0),P0L11818S4O0.box),((0,11818,5,0),P0L11818S5O0.box),((0,11818,6,0),P0L11818S6O0.box),((0,11819,1,0),P0L11819S1O0.box),((0,11819,3,0),P0L11819S3O0.box),((0,11834,0,0),P0L11834S0O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP0L11816S2O0 : source (0,11816,2,0) = some P0L11816S2O0.box := by decide +kernel
theorem sourceP0L11816S3O0 : source (0,11816,3,0) = some P0L11816S3O0.box := by decide +kernel
theorem sourceP0L11816S4O0 : source (0,11816,4,0) = some P0L11816S4O0.box := by decide +kernel
theorem sourceP0L11816S5O0 : source (0,11816,5,0) = some P0L11816S5O0.box := by decide +kernel
theorem sourceP0L11816S6O0 : source (0,11816,6,0) = some P0L11816S6O0.box := by decide +kernel
theorem sourceP0L11816S7O0 : source (0,11816,7,0) = some P0L11816S7O0.box := by decide +kernel
theorem sourceP0L11816S8O0 : source (0,11816,8,0) = some P0L11816S8O0.box := by decide +kernel
theorem sourceP0L11818S0O0 : source (0,11818,0,0) = some P0L11818S0O0.box := by decide +kernel
theorem sourceP0L11818S2O0 : source (0,11818,2,0) = some P0L11818S2O0.box := by decide +kernel
theorem sourceP0L11818S3O0 : source (0,11818,3,0) = some P0L11818S3O0.box := by decide +kernel
theorem sourceP0L11818S4O0 : source (0,11818,4,0) = some P0L11818S4O0.box := by decide +kernel
theorem sourceP0L11818S5O0 : source (0,11818,5,0) = some P0L11818S5O0.box := by decide +kernel
theorem sourceP0L11818S6O0 : source (0,11818,6,0) = some P0L11818S6O0.box := by decide +kernel
theorem sourceP0L11819S1O0 : source (0,11819,1,0) = some P0L11819S1O0.box := by decide +kernel
theorem sourceP0L11819S3O0 : source (0,11819,3,0) = some P0L11819S3O0.box := by decide +kernel
theorem sourceP0L11834S0O0 : source (0,11834,0,0) = some P0L11834S0O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (0,11816,2,0) ∨ k = (0,11816,3,0) ∨ k = (0,11816,4,0) ∨ k = (0,11816,5,0) ∨ k = (0,11816,6,0) ∨ k = (0,11816,7,0) ∨ k = (0,11816,8,0) ∨ k = (0,11818,0,0) ∨ k = (0,11818,2,0) ∨ k = (0,11818,3,0) ∨ k = (0,11818,4,0) ∨ k = (0,11818,5,0) ∨ k = (0,11818,6,0) ∨ k = (0,11819,1,0) ∨ k = (0,11819,3,0) ∨ k = (0,11834,0,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0000.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P0L11816S2O0.box = b := Option.some.inj (sourceP0L11816S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0042.rowP0L11816S2O0 p w inside
  · subst k
    have same : P0L11816S3O0.box = b := Option.some.inj (sourceP0L11816S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0042.rowP0L11816S3O0 p w inside
  · subst k
    have same : P0L11816S4O0.box = b := Option.some.inj (sourceP0L11816S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0042.rowP0L11816S4O0 p w inside
  · subst k
    have same : P0L11816S5O0.box = b := Option.some.inj (sourceP0L11816S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0042.rowP0L11816S5O0 p w inside
  · subst k
    have same : P0L11816S6O0.box = b := Option.some.inj (sourceP0L11816S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0042.rowP0L11816S6O0 p w inside
  · subst k
    have same : P0L11816S7O0.box = b := Option.some.inj (sourceP0L11816S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0042.rowP0L11816S7O0 p w inside
  · subst k
    have same : P0L11816S8O0.box = b := Option.some.inj (sourceP0L11816S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0042.rowP0L11816S8O0 p w inside
  · subst k
    have same : P0L11818S0O0.box = b := Option.some.inj (sourceP0L11818S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0042.rowP0L11818S0O0 p w inside
  · subst k
    have same : P0L11818S2O0.box = b := Option.some.inj (sourceP0L11818S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0042.rowP0L11818S2O0 p w inside
  · subst k
    have same : P0L11818S3O0.box = b := Option.some.inj (sourceP0L11818S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0042.rowP0L11818S3O0 p w inside
  · subst k
    have same : P0L11818S4O0.box = b := Option.some.inj (sourceP0L11818S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0042.rowP0L11818S4O0 p w inside
  · subst k
    have same : P0L11818S5O0.box = b := Option.some.inj (sourceP0L11818S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0042.rowP0L11818S5O0 p w inside
  · subst k
    have same : P0L11818S6O0.box = b := Option.some.inj (sourceP0L11818S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0042.rowP0L11818S6O0 p w inside
  · subst k
    have same : P0L11819S1O0.box = b := Option.some.inj (sourceP0L11819S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0042.rowP0L11819S1O0 p w inside
  · subst k
    have same : P0L11819S3O0.box = b := Option.some.inj (sourceP0L11819S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0042.rowP0L11819S3O0 p w inside
  · subst k
    have same : P0L11834S0O0.box = b := Option.some.inj (sourceP0L11834S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0042.rowP0L11834S0O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0000Block0042
