import Cloud.Route.Crop.AppliedLinksPart0784Block0020
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0784Block0020
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((784,12729,9,0),P784L12729S9O0.box),((784,12729,12,0),P784L12729S12O0.box),((784,12729,14,0),P784L12729S14O0.box),((784,12729,15,0),P784L12729S15O0.box),((784,12729,16,0),P784L12729S16O0.box),((784,12729,18,0),P784L12729S18O0.box),((784,12753,0,0),P784L12753S0O0.box),((784,12753,1,0),P784L12753S1O0.box),((784,12753,2,0),P784L12753S2O0.box),((784,12753,3,0),P784L12753S3O0.box),((784,12753,4,0),P784L12753S4O0.box),((784,12753,5,0),P784L12753S5O0.box),((784,12753,6,0),P784L12753S6O0.box),((784,12753,7,0),P784L12753S7O0.box),((784,12753,8,0),P784L12753S8O0.box),((784,12753,9,0),P784L12753S9O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP784L12729S9O0 : source (784,12729,9,0) = some P784L12729S9O0.box := by decide +kernel
theorem sourceP784L12729S12O0 : source (784,12729,12,0) = some P784L12729S12O0.box := by decide +kernel
theorem sourceP784L12729S14O0 : source (784,12729,14,0) = some P784L12729S14O0.box := by decide +kernel
theorem sourceP784L12729S15O0 : source (784,12729,15,0) = some P784L12729S15O0.box := by decide +kernel
theorem sourceP784L12729S16O0 : source (784,12729,16,0) = some P784L12729S16O0.box := by decide +kernel
theorem sourceP784L12729S18O0 : source (784,12729,18,0) = some P784L12729S18O0.box := by decide +kernel
theorem sourceP784L12753S0O0 : source (784,12753,0,0) = some P784L12753S0O0.box := by decide +kernel
theorem sourceP784L12753S1O0 : source (784,12753,1,0) = some P784L12753S1O0.box := by decide +kernel
theorem sourceP784L12753S2O0 : source (784,12753,2,0) = some P784L12753S2O0.box := by decide +kernel
theorem sourceP784L12753S3O0 : source (784,12753,3,0) = some P784L12753S3O0.box := by decide +kernel
theorem sourceP784L12753S4O0 : source (784,12753,4,0) = some P784L12753S4O0.box := by decide +kernel
theorem sourceP784L12753S5O0 : source (784,12753,5,0) = some P784L12753S5O0.box := by decide +kernel
theorem sourceP784L12753S6O0 : source (784,12753,6,0) = some P784L12753S6O0.box := by decide +kernel
theorem sourceP784L12753S7O0 : source (784,12753,7,0) = some P784L12753S7O0.box := by decide +kernel
theorem sourceP784L12753S8O0 : source (784,12753,8,0) = some P784L12753S8O0.box := by decide +kernel
theorem sourceP784L12753S9O0 : source (784,12753,9,0) = some P784L12753S9O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (784,12729,9,0) ∨ k = (784,12729,12,0) ∨ k = (784,12729,14,0) ∨ k = (784,12729,15,0) ∨ k = (784,12729,16,0) ∨ k = (784,12729,18,0) ∨ k = (784,12753,0,0) ∨ k = (784,12753,1,0) ∨ k = (784,12753,2,0) ∨ k = (784,12753,3,0) ∨ k = (784,12753,4,0) ∨ k = (784,12753,5,0) ∨ k = (784,12753,6,0) ∨ k = (784,12753,7,0) ∨ k = (784,12753,8,0) ∨ k = (784,12753,9,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0784.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P784L12729S9O0.box = b := Option.some.inj (sourceP784L12729S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0020.rowP784L12729S9O0 p w inside
  · subst k
    have same : P784L12729S12O0.box = b := Option.some.inj (sourceP784L12729S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0020.rowP784L12729S12O0 p w inside
  · subst k
    have same : P784L12729S14O0.box = b := Option.some.inj (sourceP784L12729S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0020.rowP784L12729S14O0 p w inside
  · subst k
    have same : P784L12729S15O0.box = b := Option.some.inj (sourceP784L12729S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0020.rowP784L12729S15O0 p w inside
  · subst k
    have same : P784L12729S16O0.box = b := Option.some.inj (sourceP784L12729S16O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0020.rowP784L12729S16O0 p w inside
  · subst k
    have same : P784L12729S18O0.box = b := Option.some.inj (sourceP784L12729S18O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0020.rowP784L12729S18O0 p w inside
  · subst k
    have same : P784L12753S0O0.box = b := Option.some.inj (sourceP784L12753S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0020.rowP784L12753S0O0 p w inside
  · subst k
    have same : P784L12753S1O0.box = b := Option.some.inj (sourceP784L12753S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0020.rowP784L12753S1O0 p w inside
  · subst k
    have same : P784L12753S2O0.box = b := Option.some.inj (sourceP784L12753S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0020.rowP784L12753S2O0 p w inside
  · subst k
    have same : P784L12753S3O0.box = b := Option.some.inj (sourceP784L12753S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0020.rowP784L12753S3O0 p w inside
  · subst k
    have same : P784L12753S4O0.box = b := Option.some.inj (sourceP784L12753S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0020.rowP784L12753S4O0 p w inside
  · subst k
    have same : P784L12753S5O0.box = b := Option.some.inj (sourceP784L12753S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0020.rowP784L12753S5O0 p w inside
  · subst k
    have same : P784L12753S6O0.box = b := Option.some.inj (sourceP784L12753S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0020.rowP784L12753S6O0 p w inside
  · subst k
    have same : P784L12753S7O0.box = b := Option.some.inj (sourceP784L12753S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0020.rowP784L12753S7O0 p w inside
  · subst k
    have same : P784L12753S8O0.box = b := Option.some.inj (sourceP784L12753S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0020.rowP784L12753S8O0 p w inside
  · subst k
    have same : P784L12753S9O0.box = b := Option.some.inj (sourceP784L12753S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0020.rowP784L12753S9O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0784Block0020
