import Cloud.Route.Crop.AppliedLinksPart0784Block0001
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0784Block0001
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((784,413,15,0),P784L413S15O0.box),((784,413,16,0),P784L413S16O0.box),((784,422,0,0),P784L422S0O0.box),((784,428,0,0),P784L428S0O0.box),((784,428,1,0),P784L428S1O0.box),((784,428,2,0),P784L428S2O0.box),((784,428,3,0),P784L428S3O0.box),((784,428,4,0),P784L428S4O0.box),((784,428,5,0),P784L428S5O0.box),((784,428,6,0),P784L428S6O0.box),((784,428,7,0),P784L428S7O0.box),((784,428,8,0),P784L428S8O0.box),((784,428,9,0),P784L428S9O0.box),((784,428,11,0),P784L428S11O0.box),((784,428,12,0),P784L428S12O0.box),((784,874,5,0),P784L874S5O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP784L413S15O0 : source (784,413,15,0) = some P784L413S15O0.box := by decide +kernel
theorem sourceP784L413S16O0 : source (784,413,16,0) = some P784L413S16O0.box := by decide +kernel
theorem sourceP784L422S0O0 : source (784,422,0,0) = some P784L422S0O0.box := by decide +kernel
theorem sourceP784L428S0O0 : source (784,428,0,0) = some P784L428S0O0.box := by decide +kernel
theorem sourceP784L428S1O0 : source (784,428,1,0) = some P784L428S1O0.box := by decide +kernel
theorem sourceP784L428S2O0 : source (784,428,2,0) = some P784L428S2O0.box := by decide +kernel
theorem sourceP784L428S3O0 : source (784,428,3,0) = some P784L428S3O0.box := by decide +kernel
theorem sourceP784L428S4O0 : source (784,428,4,0) = some P784L428S4O0.box := by decide +kernel
theorem sourceP784L428S5O0 : source (784,428,5,0) = some P784L428S5O0.box := by decide +kernel
theorem sourceP784L428S6O0 : source (784,428,6,0) = some P784L428S6O0.box := by decide +kernel
theorem sourceP784L428S7O0 : source (784,428,7,0) = some P784L428S7O0.box := by decide +kernel
theorem sourceP784L428S8O0 : source (784,428,8,0) = some P784L428S8O0.box := by decide +kernel
theorem sourceP784L428S9O0 : source (784,428,9,0) = some P784L428S9O0.box := by decide +kernel
theorem sourceP784L428S11O0 : source (784,428,11,0) = some P784L428S11O0.box := by decide +kernel
theorem sourceP784L428S12O0 : source (784,428,12,0) = some P784L428S12O0.box := by decide +kernel
theorem sourceP784L874S5O0 : source (784,874,5,0) = some P784L874S5O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (784,413,15,0) ∨ k = (784,413,16,0) ∨ k = (784,422,0,0) ∨ k = (784,428,0,0) ∨ k = (784,428,1,0) ∨ k = (784,428,2,0) ∨ k = (784,428,3,0) ∨ k = (784,428,4,0) ∨ k = (784,428,5,0) ∨ k = (784,428,6,0) ∨ k = (784,428,7,0) ∨ k = (784,428,8,0) ∨ k = (784,428,9,0) ∨ k = (784,428,11,0) ∨ k = (784,428,12,0) ∨ k = (784,874,5,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0784.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P784L413S15O0.box = b := Option.some.inj (sourceP784L413S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0001.rowP784L413S15O0 p w inside
  · subst k
    have same : P784L413S16O0.box = b := Option.some.inj (sourceP784L413S16O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0001.rowP784L413S16O0 p w inside
  · subst k
    have same : P784L422S0O0.box = b := Option.some.inj (sourceP784L422S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0001.rowP784L422S0O0 p w inside
  · subst k
    have same : P784L428S0O0.box = b := Option.some.inj (sourceP784L428S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0001.rowP784L428S0O0 p w inside
  · subst k
    have same : P784L428S1O0.box = b := Option.some.inj (sourceP784L428S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0001.rowP784L428S1O0 p w inside
  · subst k
    have same : P784L428S2O0.box = b := Option.some.inj (sourceP784L428S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0001.rowP784L428S2O0 p w inside
  · subst k
    have same : P784L428S3O0.box = b := Option.some.inj (sourceP784L428S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0001.rowP784L428S3O0 p w inside
  · subst k
    have same : P784L428S4O0.box = b := Option.some.inj (sourceP784L428S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0001.rowP784L428S4O0 p w inside
  · subst k
    have same : P784L428S5O0.box = b := Option.some.inj (sourceP784L428S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0001.rowP784L428S5O0 p w inside
  · subst k
    have same : P784L428S6O0.box = b := Option.some.inj (sourceP784L428S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0001.rowP784L428S6O0 p w inside
  · subst k
    have same : P784L428S7O0.box = b := Option.some.inj (sourceP784L428S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0001.rowP784L428S7O0 p w inside
  · subst k
    have same : P784L428S8O0.box = b := Option.some.inj (sourceP784L428S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0001.rowP784L428S8O0 p w inside
  · subst k
    have same : P784L428S9O0.box = b := Option.some.inj (sourceP784L428S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0001.rowP784L428S9O0 p w inside
  · subst k
    have same : P784L428S11O0.box = b := Option.some.inj (sourceP784L428S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0001.rowP784L428S11O0 p w inside
  · subst k
    have same : P784L428S12O0.box = b := Option.some.inj (sourceP784L428S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0001.rowP784L428S12O0 p w inside
  · subst k
    have same : P784L874S5O0.box = b := Option.some.inj (sourceP784L874S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0001.rowP784L874S5O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0784Block0001
