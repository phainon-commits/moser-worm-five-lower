import Cloud.Route.Crop.AppliedLinksPart0768Block0244
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0244
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,33392,2,0),P768L33392S2O0.box),((768,33392,3,0),P768L33392S3O0.box),((768,33395,0,0),P768L33395S0O0.box),((768,34007,6,0),P768L34007S6O0.box),((768,34007,7,0),P768L34007S7O0.box),((768,34138,6,0),P768L34138S6O0.box),((768,34138,7,0),P768L34138S7O0.box),((768,34138,8,0),P768L34138S8O0.box),((768,34138,9,0),P768L34138S9O0.box),((768,34138,10,0),P768L34138S10O0.box),((768,34172,2,0),P768L34172S2O0.box),((768,34172,3,0),P768L34172S3O0.box),((768,34172,4,0),P768L34172S4O0.box),((768,34172,7,0),P768L34172S7O0.box),((768,34172,8,0),P768L34172S8O0.box),((768,34186,0,0),P768L34186S0O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L33392S2O0 : source (768,33392,2,0) = some P768L33392S2O0.box := by decide +kernel
theorem sourceP768L33392S3O0 : source (768,33392,3,0) = some P768L33392S3O0.box := by decide +kernel
theorem sourceP768L33395S0O0 : source (768,33395,0,0) = some P768L33395S0O0.box := by decide +kernel
theorem sourceP768L34007S6O0 : source (768,34007,6,0) = some P768L34007S6O0.box := by decide +kernel
theorem sourceP768L34007S7O0 : source (768,34007,7,0) = some P768L34007S7O0.box := by decide +kernel
theorem sourceP768L34138S6O0 : source (768,34138,6,0) = some P768L34138S6O0.box := by decide +kernel
theorem sourceP768L34138S7O0 : source (768,34138,7,0) = some P768L34138S7O0.box := by decide +kernel
theorem sourceP768L34138S8O0 : source (768,34138,8,0) = some P768L34138S8O0.box := by decide +kernel
theorem sourceP768L34138S9O0 : source (768,34138,9,0) = some P768L34138S9O0.box := by decide +kernel
theorem sourceP768L34138S10O0 : source (768,34138,10,0) = some P768L34138S10O0.box := by decide +kernel
theorem sourceP768L34172S2O0 : source (768,34172,2,0) = some P768L34172S2O0.box := by decide +kernel
theorem sourceP768L34172S3O0 : source (768,34172,3,0) = some P768L34172S3O0.box := by decide +kernel
theorem sourceP768L34172S4O0 : source (768,34172,4,0) = some P768L34172S4O0.box := by decide +kernel
theorem sourceP768L34172S7O0 : source (768,34172,7,0) = some P768L34172S7O0.box := by decide +kernel
theorem sourceP768L34172S8O0 : source (768,34172,8,0) = some P768L34172S8O0.box := by decide +kernel
theorem sourceP768L34186S0O0 : source (768,34186,0,0) = some P768L34186S0O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,33392,2,0) ∨ k = (768,33392,3,0) ∨ k = (768,33395,0,0) ∨ k = (768,34007,6,0) ∨ k = (768,34007,7,0) ∨ k = (768,34138,6,0) ∨ k = (768,34138,7,0) ∨ k = (768,34138,8,0) ∨ k = (768,34138,9,0) ∨ k = (768,34138,10,0) ∨ k = (768,34172,2,0) ∨ k = (768,34172,3,0) ∨ k = (768,34172,4,0) ∨ k = (768,34172,7,0) ∨ k = (768,34172,8,0) ∨ k = (768,34186,0,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L33392S2O0.box = b := Option.some.inj (sourceP768L33392S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0244.rowP768L33392S2O0 p w inside
  · subst k
    have same : P768L33392S3O0.box = b := Option.some.inj (sourceP768L33392S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0244.rowP768L33392S3O0 p w inside
  · subst k
    have same : P768L33395S0O0.box = b := Option.some.inj (sourceP768L33395S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0244.rowP768L33395S0O0 p w inside
  · subst k
    have same : P768L34007S6O0.box = b := Option.some.inj (sourceP768L34007S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0244.rowP768L34007S6O0 p w inside
  · subst k
    have same : P768L34007S7O0.box = b := Option.some.inj (sourceP768L34007S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0244.rowP768L34007S7O0 p w inside
  · subst k
    have same : P768L34138S6O0.box = b := Option.some.inj (sourceP768L34138S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0244.rowP768L34138S6O0 p w inside
  · subst k
    have same : P768L34138S7O0.box = b := Option.some.inj (sourceP768L34138S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0244.rowP768L34138S7O0 p w inside
  · subst k
    have same : P768L34138S8O0.box = b := Option.some.inj (sourceP768L34138S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0244.rowP768L34138S8O0 p w inside
  · subst k
    have same : P768L34138S9O0.box = b := Option.some.inj (sourceP768L34138S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0244.rowP768L34138S9O0 p w inside
  · subst k
    have same : P768L34138S10O0.box = b := Option.some.inj (sourceP768L34138S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0244.rowP768L34138S10O0 p w inside
  · subst k
    have same : P768L34172S2O0.box = b := Option.some.inj (sourceP768L34172S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0244.rowP768L34172S2O0 p w inside
  · subst k
    have same : P768L34172S3O0.box = b := Option.some.inj (sourceP768L34172S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0244.rowP768L34172S3O0 p w inside
  · subst k
    have same : P768L34172S4O0.box = b := Option.some.inj (sourceP768L34172S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0244.rowP768L34172S4O0 p w inside
  · subst k
    have same : P768L34172S7O0.box = b := Option.some.inj (sourceP768L34172S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0244.rowP768L34172S7O0 p w inside
  · subst k
    have same : P768L34172S8O0.box = b := Option.some.inj (sourceP768L34172S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0244.rowP768L34172S8O0 p w inside
  · subst k
    have same : P768L34186S0O0.box = b := Option.some.inj (sourceP768L34186S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0244.rowP768L34186S0O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0244
