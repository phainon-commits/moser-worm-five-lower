import Cloud.Route.Crop.AppliedLinksPart0880Block0011
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0880Block0011
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((880,11587,1,0),P880L11587S1O0.box),((880,11595,0,0),P880L11595S0O0.box),((880,11679,0,0),P880L11679S0O0.box),((880,11682,4,0),P880L11682S4O0.box),((880,11682,5,0),P880L11682S5O0.box),((880,11682,6,0),P880L11682S6O0.box),((880,11682,7,0),P880L11682S7O0.box),((880,11683,5,0),P880L11683S5O0.box),((880,11683,6,0),P880L11683S6O0.box),((880,11716,4,0),P880L11716S4O0.box),((880,11716,5,0),P880L11716S5O0.box),((880,11716,16,0),P880L11716S16O0.box),((880,11716,17,0),P880L11716S17O0.box),((880,11730,1,0),P880L11730S1O0.box),((880,11730,2,0),P880L11730S2O0.box),((880,11730,3,0),P880L11730S3O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP880L11587S1O0 : source (880,11587,1,0) = some P880L11587S1O0.box := by decide +kernel
theorem sourceP880L11595S0O0 : source (880,11595,0,0) = some P880L11595S0O0.box := by decide +kernel
theorem sourceP880L11679S0O0 : source (880,11679,0,0) = some P880L11679S0O0.box := by decide +kernel
theorem sourceP880L11682S4O0 : source (880,11682,4,0) = some P880L11682S4O0.box := by decide +kernel
theorem sourceP880L11682S5O0 : source (880,11682,5,0) = some P880L11682S5O0.box := by decide +kernel
theorem sourceP880L11682S6O0 : source (880,11682,6,0) = some P880L11682S6O0.box := by decide +kernel
theorem sourceP880L11682S7O0 : source (880,11682,7,0) = some P880L11682S7O0.box := by decide +kernel
theorem sourceP880L11683S5O0 : source (880,11683,5,0) = some P880L11683S5O0.box := by decide +kernel
theorem sourceP880L11683S6O0 : source (880,11683,6,0) = some P880L11683S6O0.box := by decide +kernel
theorem sourceP880L11716S4O0 : source (880,11716,4,0) = some P880L11716S4O0.box := by decide +kernel
theorem sourceP880L11716S5O0 : source (880,11716,5,0) = some P880L11716S5O0.box := by decide +kernel
theorem sourceP880L11716S16O0 : source (880,11716,16,0) = some P880L11716S16O0.box := by decide +kernel
theorem sourceP880L11716S17O0 : source (880,11716,17,0) = some P880L11716S17O0.box := by decide +kernel
theorem sourceP880L11730S1O0 : source (880,11730,1,0) = some P880L11730S1O0.box := by decide +kernel
theorem sourceP880L11730S2O0 : source (880,11730,2,0) = some P880L11730S2O0.box := by decide +kernel
theorem sourceP880L11730S3O0 : source (880,11730,3,0) = some P880L11730S3O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (880,11587,1,0) ∨ k = (880,11595,0,0) ∨ k = (880,11679,0,0) ∨ k = (880,11682,4,0) ∨ k = (880,11682,5,0) ∨ k = (880,11682,6,0) ∨ k = (880,11682,7,0) ∨ k = (880,11683,5,0) ∨ k = (880,11683,6,0) ∨ k = (880,11716,4,0) ∨ k = (880,11716,5,0) ∨ k = (880,11716,16,0) ∨ k = (880,11716,17,0) ∨ k = (880,11730,1,0) ∨ k = (880,11730,2,0) ∨ k = (880,11730,3,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0880.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P880L11587S1O0.box = b := Option.some.inj (sourceP880L11587S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0011.rowP880L11587S1O0 p w inside
  · subst k
    have same : P880L11595S0O0.box = b := Option.some.inj (sourceP880L11595S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0011.rowP880L11595S0O0 p w inside
  · subst k
    have same : P880L11679S0O0.box = b := Option.some.inj (sourceP880L11679S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0011.rowP880L11679S0O0 p w inside
  · subst k
    have same : P880L11682S4O0.box = b := Option.some.inj (sourceP880L11682S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0011.rowP880L11682S4O0 p w inside
  · subst k
    have same : P880L11682S5O0.box = b := Option.some.inj (sourceP880L11682S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0011.rowP880L11682S5O0 p w inside
  · subst k
    have same : P880L11682S6O0.box = b := Option.some.inj (sourceP880L11682S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0011.rowP880L11682S6O0 p w inside
  · subst k
    have same : P880L11682S7O0.box = b := Option.some.inj (sourceP880L11682S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0011.rowP880L11682S7O0 p w inside
  · subst k
    have same : P880L11683S5O0.box = b := Option.some.inj (sourceP880L11683S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0011.rowP880L11683S5O0 p w inside
  · subst k
    have same : P880L11683S6O0.box = b := Option.some.inj (sourceP880L11683S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0011.rowP880L11683S6O0 p w inside
  · subst k
    have same : P880L11716S4O0.box = b := Option.some.inj (sourceP880L11716S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0011.rowP880L11716S4O0 p w inside
  · subst k
    have same : P880L11716S5O0.box = b := Option.some.inj (sourceP880L11716S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0011.rowP880L11716S5O0 p w inside
  · subst k
    have same : P880L11716S16O0.box = b := Option.some.inj (sourceP880L11716S16O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0011.rowP880L11716S16O0 p w inside
  · subst k
    have same : P880L11716S17O0.box = b := Option.some.inj (sourceP880L11716S17O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0011.rowP880L11716S17O0 p w inside
  · subst k
    have same : P880L11730S1O0.box = b := Option.some.inj (sourceP880L11730S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0011.rowP880L11730S1O0 p w inside
  · subst k
    have same : P880L11730S2O0.box = b := Option.some.inj (sourceP880L11730S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0011.rowP880L11730S2O0 p w inside
  · subst k
    have same : P880L11730S3O0.box = b := Option.some.inj (sourceP880L11730S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0011.rowP880L11730S3O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0880Block0011
