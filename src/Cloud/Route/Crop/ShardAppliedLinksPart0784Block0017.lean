import Cloud.Route.Crop.AppliedLinksPart0784Block0017
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0784Block0017
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((784,11436,8,0),P784L11436S8O0.box),((784,11444,0,0),P784L11444S0O0.box),((784,11456,0,0),P784L11456S0O0.box),((784,11536,4,0),P784L11536S4O0.box),((784,11543,3,0),P784L11543S3O0.box),((784,11543,4,0),P784L11543S4O0.box),((784,11543,6,0),P784L11543S6O0.box),((784,11578,1,0),P784L11578S1O0.box),((784,11616,6,0),P784L11616S6O0.box),((784,11616,7,0),P784L11616S7O0.box),((784,11646,13,0),P784L11646S13O0.box),((784,11646,14,0),P784L11646S14O0.box),((784,11646,17,0),P784L11646S17O0.box),((784,11646,18,0),P784L11646S18O0.box),((784,11649,10,0),P784L11649S10O0.box),((784,11650,2,0),P784L11650S2O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP784L11436S8O0 : source (784,11436,8,0) = some P784L11436S8O0.box := by decide +kernel
theorem sourceP784L11444S0O0 : source (784,11444,0,0) = some P784L11444S0O0.box := by decide +kernel
theorem sourceP784L11456S0O0 : source (784,11456,0,0) = some P784L11456S0O0.box := by decide +kernel
theorem sourceP784L11536S4O0 : source (784,11536,4,0) = some P784L11536S4O0.box := by decide +kernel
theorem sourceP784L11543S3O0 : source (784,11543,3,0) = some P784L11543S3O0.box := by decide +kernel
theorem sourceP784L11543S4O0 : source (784,11543,4,0) = some P784L11543S4O0.box := by decide +kernel
theorem sourceP784L11543S6O0 : source (784,11543,6,0) = some P784L11543S6O0.box := by decide +kernel
theorem sourceP784L11578S1O0 : source (784,11578,1,0) = some P784L11578S1O0.box := by decide +kernel
theorem sourceP784L11616S6O0 : source (784,11616,6,0) = some P784L11616S6O0.box := by decide +kernel
theorem sourceP784L11616S7O0 : source (784,11616,7,0) = some P784L11616S7O0.box := by decide +kernel
theorem sourceP784L11646S13O0 : source (784,11646,13,0) = some P784L11646S13O0.box := by decide +kernel
theorem sourceP784L11646S14O0 : source (784,11646,14,0) = some P784L11646S14O0.box := by decide +kernel
theorem sourceP784L11646S17O0 : source (784,11646,17,0) = some P784L11646S17O0.box := by decide +kernel
theorem sourceP784L11646S18O0 : source (784,11646,18,0) = some P784L11646S18O0.box := by decide +kernel
theorem sourceP784L11649S10O0 : source (784,11649,10,0) = some P784L11649S10O0.box := by decide +kernel
theorem sourceP784L11650S2O0 : source (784,11650,2,0) = some P784L11650S2O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (784,11436,8,0) ∨ k = (784,11444,0,0) ∨ k = (784,11456,0,0) ∨ k = (784,11536,4,0) ∨ k = (784,11543,3,0) ∨ k = (784,11543,4,0) ∨ k = (784,11543,6,0) ∨ k = (784,11578,1,0) ∨ k = (784,11616,6,0) ∨ k = (784,11616,7,0) ∨ k = (784,11646,13,0) ∨ k = (784,11646,14,0) ∨ k = (784,11646,17,0) ∨ k = (784,11646,18,0) ∨ k = (784,11649,10,0) ∨ k = (784,11650,2,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0784.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P784L11436S8O0.box = b := Option.some.inj (sourceP784L11436S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0017.rowP784L11436S8O0 p w inside
  · subst k
    have same : P784L11444S0O0.box = b := Option.some.inj (sourceP784L11444S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0017.rowP784L11444S0O0 p w inside
  · subst k
    have same : P784L11456S0O0.box = b := Option.some.inj (sourceP784L11456S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0017.rowP784L11456S0O0 p w inside
  · subst k
    have same : P784L11536S4O0.box = b := Option.some.inj (sourceP784L11536S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0017.rowP784L11536S4O0 p w inside
  · subst k
    have same : P784L11543S3O0.box = b := Option.some.inj (sourceP784L11543S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0017.rowP784L11543S3O0 p w inside
  · subst k
    have same : P784L11543S4O0.box = b := Option.some.inj (sourceP784L11543S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0017.rowP784L11543S4O0 p w inside
  · subst k
    have same : P784L11543S6O0.box = b := Option.some.inj (sourceP784L11543S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0017.rowP784L11543S6O0 p w inside
  · subst k
    have same : P784L11578S1O0.box = b := Option.some.inj (sourceP784L11578S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0017.rowP784L11578S1O0 p w inside
  · subst k
    have same : P784L11616S6O0.box = b := Option.some.inj (sourceP784L11616S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0017.rowP784L11616S6O0 p w inside
  · subst k
    have same : P784L11616S7O0.box = b := Option.some.inj (sourceP784L11616S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0017.rowP784L11616S7O0 p w inside
  · subst k
    have same : P784L11646S13O0.box = b := Option.some.inj (sourceP784L11646S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0017.rowP784L11646S13O0 p w inside
  · subst k
    have same : P784L11646S14O0.box = b := Option.some.inj (sourceP784L11646S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0017.rowP784L11646S14O0 p w inside
  · subst k
    have same : P784L11646S17O0.box = b := Option.some.inj (sourceP784L11646S17O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0017.rowP784L11646S17O0 p w inside
  · subst k
    have same : P784L11646S18O0.box = b := Option.some.inj (sourceP784L11646S18O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0017.rowP784L11646S18O0 p w inside
  · subst k
    have same : P784L11649S10O0.box = b := Option.some.inj (sourceP784L11649S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0017.rowP784L11649S10O0 p w inside
  · subst k
    have same : P784L11650S2O0.box = b := Option.some.inj (sourceP784L11650S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0017.rowP784L11650S2O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0784Block0017
