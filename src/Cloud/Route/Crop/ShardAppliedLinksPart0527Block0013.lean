import Cloud.Route.Crop.AppliedLinksPart0527Block0013
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0527Block0013
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((527,1211,2,0),P527L1211S2O0.box),((527,1211,3,0),P527L1211S3O0.box),((527,1211,4,0),P527L1211S4O0.box),((527,1211,5,0),P527L1211S5O0.box),((527,1211,6,0),P527L1211S6O0.box),((527,1211,7,0),P527L1211S7O0.box),((527,1211,8,0),P527L1211S8O0.box),((527,1211,9,0),P527L1211S9O0.box),((527,1211,10,0),P527L1211S10O0.box),((527,1211,11,0),P527L1211S11O0.box),((527,1211,12,0),P527L1211S12O0.box),((527,1211,13,0),P527L1211S13O0.box),((527,1211,14,0),P527L1211S14O0.box),((527,1211,15,0),P527L1211S15O0.box),((527,1211,16,0),P527L1211S16O0.box),((527,1211,17,0),P527L1211S17O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP527L1211S2O0 : source (527,1211,2,0) = some P527L1211S2O0.box := by decide +kernel
theorem sourceP527L1211S3O0 : source (527,1211,3,0) = some P527L1211S3O0.box := by decide +kernel
theorem sourceP527L1211S4O0 : source (527,1211,4,0) = some P527L1211S4O0.box := by decide +kernel
theorem sourceP527L1211S5O0 : source (527,1211,5,0) = some P527L1211S5O0.box := by decide +kernel
theorem sourceP527L1211S6O0 : source (527,1211,6,0) = some P527L1211S6O0.box := by decide +kernel
theorem sourceP527L1211S7O0 : source (527,1211,7,0) = some P527L1211S7O0.box := by decide +kernel
theorem sourceP527L1211S8O0 : source (527,1211,8,0) = some P527L1211S8O0.box := by decide +kernel
theorem sourceP527L1211S9O0 : source (527,1211,9,0) = some P527L1211S9O0.box := by decide +kernel
theorem sourceP527L1211S10O0 : source (527,1211,10,0) = some P527L1211S10O0.box := by decide +kernel
theorem sourceP527L1211S11O0 : source (527,1211,11,0) = some P527L1211S11O0.box := by decide +kernel
theorem sourceP527L1211S12O0 : source (527,1211,12,0) = some P527L1211S12O0.box := by decide +kernel
theorem sourceP527L1211S13O0 : source (527,1211,13,0) = some P527L1211S13O0.box := by decide +kernel
theorem sourceP527L1211S14O0 : source (527,1211,14,0) = some P527L1211S14O0.box := by decide +kernel
theorem sourceP527L1211S15O0 : source (527,1211,15,0) = some P527L1211S15O0.box := by decide +kernel
theorem sourceP527L1211S16O0 : source (527,1211,16,0) = some P527L1211S16O0.box := by decide +kernel
theorem sourceP527L1211S17O0 : source (527,1211,17,0) = some P527L1211S17O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (527,1211,2,0) ∨ k = (527,1211,3,0) ∨ k = (527,1211,4,0) ∨ k = (527,1211,5,0) ∨ k = (527,1211,6,0) ∨ k = (527,1211,7,0) ∨ k = (527,1211,8,0) ∨ k = (527,1211,9,0) ∨ k = (527,1211,10,0) ∨ k = (527,1211,11,0) ∨ k = (527,1211,12,0) ∨ k = (527,1211,13,0) ∨ k = (527,1211,14,0) ∨ k = (527,1211,15,0) ∨ k = (527,1211,16,0) ∨ k = (527,1211,17,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0527.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P527L1211S2O0.box = b := Option.some.inj (sourceP527L1211S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0013.rowP527L1211S2O0 p w inside
  · subst k
    have same : P527L1211S3O0.box = b := Option.some.inj (sourceP527L1211S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0013.rowP527L1211S3O0 p w inside
  · subst k
    have same : P527L1211S4O0.box = b := Option.some.inj (sourceP527L1211S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0013.rowP527L1211S4O0 p w inside
  · subst k
    have same : P527L1211S5O0.box = b := Option.some.inj (sourceP527L1211S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0013.rowP527L1211S5O0 p w inside
  · subst k
    have same : P527L1211S6O0.box = b := Option.some.inj (sourceP527L1211S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0013.rowP527L1211S6O0 p w inside
  · subst k
    have same : P527L1211S7O0.box = b := Option.some.inj (sourceP527L1211S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0013.rowP527L1211S7O0 p w inside
  · subst k
    have same : P527L1211S8O0.box = b := Option.some.inj (sourceP527L1211S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0013.rowP527L1211S8O0 p w inside
  · subst k
    have same : P527L1211S9O0.box = b := Option.some.inj (sourceP527L1211S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0013.rowP527L1211S9O0 p w inside
  · subst k
    have same : P527L1211S10O0.box = b := Option.some.inj (sourceP527L1211S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0013.rowP527L1211S10O0 p w inside
  · subst k
    have same : P527L1211S11O0.box = b := Option.some.inj (sourceP527L1211S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0013.rowP527L1211S11O0 p w inside
  · subst k
    have same : P527L1211S12O0.box = b := Option.some.inj (sourceP527L1211S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0013.rowP527L1211S12O0 p w inside
  · subst k
    have same : P527L1211S13O0.box = b := Option.some.inj (sourceP527L1211S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0013.rowP527L1211S13O0 p w inside
  · subst k
    have same : P527L1211S14O0.box = b := Option.some.inj (sourceP527L1211S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0013.rowP527L1211S14O0 p w inside
  · subst k
    have same : P527L1211S15O0.box = b := Option.some.inj (sourceP527L1211S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0013.rowP527L1211S15O0 p w inside
  · subst k
    have same : P527L1211S16O0.box = b := Option.some.inj (sourceP527L1211S16O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0013.rowP527L1211S16O0 p w inside
  · subst k
    have same : P527L1211S17O0.box = b := Option.some.inj (sourceP527L1211S17O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0013.rowP527L1211S17O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0527Block0013
