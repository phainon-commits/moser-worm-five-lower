import Cloud.Route.Crop.AppliedLinksPart0000Block0004
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0000Block0004
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((0,4620,6,0),P0L4620S6O0.box),((0,4627,0,0),P0L4627S0O0.box),((0,4627,1,0),P0L4627S1O0.box),((0,4627,2,0),P0L4627S2O0.box),((0,4627,3,0),P0L4627S3O0.box),((0,4627,4,0),P0L4627S4O0.box),((0,4627,5,0),P0L4627S5O0.box),((0,4635,1,0),P0L4635S1O0.box),((0,4635,3,0),P0L4635S3O0.box),((0,4635,4,0),P0L4635S4O0.box),((0,4680,0,0),P0L4680S0O0.box),((0,4700,0,0),P0L4700S0O0.box),((0,4700,1,0),P0L4700S1O0.box),((0,4704,1,0),P0L4704S1O0.box),((0,4707,0,0),P0L4707S0O0.box),((0,4707,1,0),P0L4707S1O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP0L4620S6O0 : source (0,4620,6,0) = some P0L4620S6O0.box := by decide +kernel
theorem sourceP0L4627S0O0 : source (0,4627,0,0) = some P0L4627S0O0.box := by decide +kernel
theorem sourceP0L4627S1O0 : source (0,4627,1,0) = some P0L4627S1O0.box := by decide +kernel
theorem sourceP0L4627S2O0 : source (0,4627,2,0) = some P0L4627S2O0.box := by decide +kernel
theorem sourceP0L4627S3O0 : source (0,4627,3,0) = some P0L4627S3O0.box := by decide +kernel
theorem sourceP0L4627S4O0 : source (0,4627,4,0) = some P0L4627S4O0.box := by decide +kernel
theorem sourceP0L4627S5O0 : source (0,4627,5,0) = some P0L4627S5O0.box := by decide +kernel
theorem sourceP0L4635S1O0 : source (0,4635,1,0) = some P0L4635S1O0.box := by decide +kernel
theorem sourceP0L4635S3O0 : source (0,4635,3,0) = some P0L4635S3O0.box := by decide +kernel
theorem sourceP0L4635S4O0 : source (0,4635,4,0) = some P0L4635S4O0.box := by decide +kernel
theorem sourceP0L4680S0O0 : source (0,4680,0,0) = some P0L4680S0O0.box := by decide +kernel
theorem sourceP0L4700S0O0 : source (0,4700,0,0) = some P0L4700S0O0.box := by decide +kernel
theorem sourceP0L4700S1O0 : source (0,4700,1,0) = some P0L4700S1O0.box := by decide +kernel
theorem sourceP0L4704S1O0 : source (0,4704,1,0) = some P0L4704S1O0.box := by decide +kernel
theorem sourceP0L4707S0O0 : source (0,4707,0,0) = some P0L4707S0O0.box := by decide +kernel
theorem sourceP0L4707S1O0 : source (0,4707,1,0) = some P0L4707S1O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (0,4620,6,0) ∨ k = (0,4627,0,0) ∨ k = (0,4627,1,0) ∨ k = (0,4627,2,0) ∨ k = (0,4627,3,0) ∨ k = (0,4627,4,0) ∨ k = (0,4627,5,0) ∨ k = (0,4635,1,0) ∨ k = (0,4635,3,0) ∨ k = (0,4635,4,0) ∨ k = (0,4680,0,0) ∨ k = (0,4700,0,0) ∨ k = (0,4700,1,0) ∨ k = (0,4704,1,0) ∨ k = (0,4707,0,0) ∨ k = (0,4707,1,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0000.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P0L4620S6O0.box = b := Option.some.inj (sourceP0L4620S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0004.rowP0L4620S6O0 p w inside
  · subst k
    have same : P0L4627S0O0.box = b := Option.some.inj (sourceP0L4627S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0004.rowP0L4627S0O0 p w inside
  · subst k
    have same : P0L4627S1O0.box = b := Option.some.inj (sourceP0L4627S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0004.rowP0L4627S1O0 p w inside
  · subst k
    have same : P0L4627S2O0.box = b := Option.some.inj (sourceP0L4627S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0004.rowP0L4627S2O0 p w inside
  · subst k
    have same : P0L4627S3O0.box = b := Option.some.inj (sourceP0L4627S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0004.rowP0L4627S3O0 p w inside
  · subst k
    have same : P0L4627S4O0.box = b := Option.some.inj (sourceP0L4627S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0004.rowP0L4627S4O0 p w inside
  · subst k
    have same : P0L4627S5O0.box = b := Option.some.inj (sourceP0L4627S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0004.rowP0L4627S5O0 p w inside
  · subst k
    have same : P0L4635S1O0.box = b := Option.some.inj (sourceP0L4635S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0004.rowP0L4635S1O0 p w inside
  · subst k
    have same : P0L4635S3O0.box = b := Option.some.inj (sourceP0L4635S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0004.rowP0L4635S3O0 p w inside
  · subst k
    have same : P0L4635S4O0.box = b := Option.some.inj (sourceP0L4635S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0004.rowP0L4635S4O0 p w inside
  · subst k
    have same : P0L4680S0O0.box = b := Option.some.inj (sourceP0L4680S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0004.rowP0L4680S0O0 p w inside
  · subst k
    have same : P0L4700S0O0.box = b := Option.some.inj (sourceP0L4700S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0004.rowP0L4700S0O0 p w inside
  · subst k
    have same : P0L4700S1O0.box = b := Option.some.inj (sourceP0L4700S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0004.rowP0L4700S1O0 p w inside
  · subst k
    have same : P0L4704S1O0.box = b := Option.some.inj (sourceP0L4704S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0004.rowP0L4704S1O0 p w inside
  · subst k
    have same : P0L4707S0O0.box = b := Option.some.inj (sourceP0L4707S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0004.rowP0L4707S0O0 p w inside
  · subst k
    have same : P0L4707S1O0.box = b := Option.some.inj (sourceP0L4707S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0004.rowP0L4707S1O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0000Block0004
