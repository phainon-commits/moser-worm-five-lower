import Cloud.Route.Crop.AppliedLinksPart0643Block0009
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0643Block0009
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((643,4101,14,0),P643L4101S14O0.box),((643,4101,15,0),P643L4101S15O0.box),((643,4101,17,0),P643L4101S17O0.box),((643,4103,0,0),P643L4103S0O0.box),((643,4103,1,0),P643L4103S1O0.box),((643,4103,2,0),P643L4103S2O0.box),((643,4103,5,0),P643L4103S5O0.box),((643,4103,7,0),P643L4103S7O0.box),((643,4103,8,0),P643L4103S8O0.box),((643,4103,13,0),P643L4103S13O0.box),((643,4103,17,0),P643L4103S17O0.box),((643,4118,1,0),P643L4118S1O0.box),((643,4118,3,0),P643L4118S3O0.box),((643,4118,5,0),P643L4118S5O0.box),((643,4118,7,0),P643L4118S7O0.box),((643,4118,9,0),P643L4118S9O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP643L4101S14O0 : source (643,4101,14,0) = some P643L4101S14O0.box := by decide +kernel
theorem sourceP643L4101S15O0 : source (643,4101,15,0) = some P643L4101S15O0.box := by decide +kernel
theorem sourceP643L4101S17O0 : source (643,4101,17,0) = some P643L4101S17O0.box := by decide +kernel
theorem sourceP643L4103S0O0 : source (643,4103,0,0) = some P643L4103S0O0.box := by decide +kernel
theorem sourceP643L4103S1O0 : source (643,4103,1,0) = some P643L4103S1O0.box := by decide +kernel
theorem sourceP643L4103S2O0 : source (643,4103,2,0) = some P643L4103S2O0.box := by decide +kernel
theorem sourceP643L4103S5O0 : source (643,4103,5,0) = some P643L4103S5O0.box := by decide +kernel
theorem sourceP643L4103S7O0 : source (643,4103,7,0) = some P643L4103S7O0.box := by decide +kernel
theorem sourceP643L4103S8O0 : source (643,4103,8,0) = some P643L4103S8O0.box := by decide +kernel
theorem sourceP643L4103S13O0 : source (643,4103,13,0) = some P643L4103S13O0.box := by decide +kernel
theorem sourceP643L4103S17O0 : source (643,4103,17,0) = some P643L4103S17O0.box := by decide +kernel
theorem sourceP643L4118S1O0 : source (643,4118,1,0) = some P643L4118S1O0.box := by decide +kernel
theorem sourceP643L4118S3O0 : source (643,4118,3,0) = some P643L4118S3O0.box := by decide +kernel
theorem sourceP643L4118S5O0 : source (643,4118,5,0) = some P643L4118S5O0.box := by decide +kernel
theorem sourceP643L4118S7O0 : source (643,4118,7,0) = some P643L4118S7O0.box := by decide +kernel
theorem sourceP643L4118S9O0 : source (643,4118,9,0) = some P643L4118S9O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (643,4101,14,0) ∨ k = (643,4101,15,0) ∨ k = (643,4101,17,0) ∨ k = (643,4103,0,0) ∨ k = (643,4103,1,0) ∨ k = (643,4103,2,0) ∨ k = (643,4103,5,0) ∨ k = (643,4103,7,0) ∨ k = (643,4103,8,0) ∨ k = (643,4103,13,0) ∨ k = (643,4103,17,0) ∨ k = (643,4118,1,0) ∨ k = (643,4118,3,0) ∨ k = (643,4118,5,0) ∨ k = (643,4118,7,0) ∨ k = (643,4118,9,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0643.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P643L4101S14O0.box = b := Option.some.inj (sourceP643L4101S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0009.rowP643L4101S14O0 p w inside
  · subst k
    have same : P643L4101S15O0.box = b := Option.some.inj (sourceP643L4101S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0009.rowP643L4101S15O0 p w inside
  · subst k
    have same : P643L4101S17O0.box = b := Option.some.inj (sourceP643L4101S17O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0009.rowP643L4101S17O0 p w inside
  · subst k
    have same : P643L4103S0O0.box = b := Option.some.inj (sourceP643L4103S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0009.rowP643L4103S0O0 p w inside
  · subst k
    have same : P643L4103S1O0.box = b := Option.some.inj (sourceP643L4103S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0009.rowP643L4103S1O0 p w inside
  · subst k
    have same : P643L4103S2O0.box = b := Option.some.inj (sourceP643L4103S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0009.rowP643L4103S2O0 p w inside
  · subst k
    have same : P643L4103S5O0.box = b := Option.some.inj (sourceP643L4103S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0009.rowP643L4103S5O0 p w inside
  · subst k
    have same : P643L4103S7O0.box = b := Option.some.inj (sourceP643L4103S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0009.rowP643L4103S7O0 p w inside
  · subst k
    have same : P643L4103S8O0.box = b := Option.some.inj (sourceP643L4103S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0009.rowP643L4103S8O0 p w inside
  · subst k
    have same : P643L4103S13O0.box = b := Option.some.inj (sourceP643L4103S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0009.rowP643L4103S13O0 p w inside
  · subst k
    have same : P643L4103S17O0.box = b := Option.some.inj (sourceP643L4103S17O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0009.rowP643L4103S17O0 p w inside
  · subst k
    have same : P643L4118S1O0.box = b := Option.some.inj (sourceP643L4118S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0009.rowP643L4118S1O0 p w inside
  · subst k
    have same : P643L4118S3O0.box = b := Option.some.inj (sourceP643L4118S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0009.rowP643L4118S3O0 p w inside
  · subst k
    have same : P643L4118S5O0.box = b := Option.some.inj (sourceP643L4118S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0009.rowP643L4118S5O0 p w inside
  · subst k
    have same : P643L4118S7O0.box = b := Option.some.inj (sourceP643L4118S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0009.rowP643L4118S7O0 p w inside
  · subst k
    have same : P643L4118S9O0.box = b := Option.some.inj (sourceP643L4118S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0009.rowP643L4118S9O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0643Block0009
