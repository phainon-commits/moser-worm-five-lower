import Cloud.Route.Crop.AppliedLinksPart0527Block0038
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0527Block0038
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((527,2670,6,0),P527L2670S6O0.box),((527,2670,7,0),P527L2670S7O0.box),((527,2670,10,0),P527L2670S10O0.box),((527,2670,11,0),P527L2670S11O0.box),((527,2670,12,0),P527L2670S12O0.box),((527,2670,13,0),P527L2670S13O0.box),((527,2670,14,0),P527L2670S14O0.box),((527,2670,16,0),P527L2670S16O0.box),((527,2670,17,0),P527L2670S17O0.box),((527,2713,0,0),P527L2713S0O0.box),((527,2713,1,0),P527L2713S1O0.box),((527,2713,2,0),P527L2713S2O0.box),((527,2713,3,0),P527L2713S3O0.box),((527,2713,4,0),P527L2713S4O0.box),((527,2713,5,0),P527L2713S5O0.box),((527,2713,6,0),P527L2713S6O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP527L2670S6O0 : source (527,2670,6,0) = some P527L2670S6O0.box := by decide +kernel
theorem sourceP527L2670S7O0 : source (527,2670,7,0) = some P527L2670S7O0.box := by decide +kernel
theorem sourceP527L2670S10O0 : source (527,2670,10,0) = some P527L2670S10O0.box := by decide +kernel
theorem sourceP527L2670S11O0 : source (527,2670,11,0) = some P527L2670S11O0.box := by decide +kernel
theorem sourceP527L2670S12O0 : source (527,2670,12,0) = some P527L2670S12O0.box := by decide +kernel
theorem sourceP527L2670S13O0 : source (527,2670,13,0) = some P527L2670S13O0.box := by decide +kernel
theorem sourceP527L2670S14O0 : source (527,2670,14,0) = some P527L2670S14O0.box := by decide +kernel
theorem sourceP527L2670S16O0 : source (527,2670,16,0) = some P527L2670S16O0.box := by decide +kernel
theorem sourceP527L2670S17O0 : source (527,2670,17,0) = some P527L2670S17O0.box := by decide +kernel
theorem sourceP527L2713S0O0 : source (527,2713,0,0) = some P527L2713S0O0.box := by decide +kernel
theorem sourceP527L2713S1O0 : source (527,2713,1,0) = some P527L2713S1O0.box := by decide +kernel
theorem sourceP527L2713S2O0 : source (527,2713,2,0) = some P527L2713S2O0.box := by decide +kernel
theorem sourceP527L2713S3O0 : source (527,2713,3,0) = some P527L2713S3O0.box := by decide +kernel
theorem sourceP527L2713S4O0 : source (527,2713,4,0) = some P527L2713S4O0.box := by decide +kernel
theorem sourceP527L2713S5O0 : source (527,2713,5,0) = some P527L2713S5O0.box := by decide +kernel
theorem sourceP527L2713S6O0 : source (527,2713,6,0) = some P527L2713S6O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (527,2670,6,0) ∨ k = (527,2670,7,0) ∨ k = (527,2670,10,0) ∨ k = (527,2670,11,0) ∨ k = (527,2670,12,0) ∨ k = (527,2670,13,0) ∨ k = (527,2670,14,0) ∨ k = (527,2670,16,0) ∨ k = (527,2670,17,0) ∨ k = (527,2713,0,0) ∨ k = (527,2713,1,0) ∨ k = (527,2713,2,0) ∨ k = (527,2713,3,0) ∨ k = (527,2713,4,0) ∨ k = (527,2713,5,0) ∨ k = (527,2713,6,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0527.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P527L2670S6O0.box = b := Option.some.inj (sourceP527L2670S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0038.rowP527L2670S6O0 p w inside
  · subst k
    have same : P527L2670S7O0.box = b := Option.some.inj (sourceP527L2670S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0038.rowP527L2670S7O0 p w inside
  · subst k
    have same : P527L2670S10O0.box = b := Option.some.inj (sourceP527L2670S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0038.rowP527L2670S10O0 p w inside
  · subst k
    have same : P527L2670S11O0.box = b := Option.some.inj (sourceP527L2670S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0038.rowP527L2670S11O0 p w inside
  · subst k
    have same : P527L2670S12O0.box = b := Option.some.inj (sourceP527L2670S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0038.rowP527L2670S12O0 p w inside
  · subst k
    have same : P527L2670S13O0.box = b := Option.some.inj (sourceP527L2670S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0038.rowP527L2670S13O0 p w inside
  · subst k
    have same : P527L2670S14O0.box = b := Option.some.inj (sourceP527L2670S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0038.rowP527L2670S14O0 p w inside
  · subst k
    have same : P527L2670S16O0.box = b := Option.some.inj (sourceP527L2670S16O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0038.rowP527L2670S16O0 p w inside
  · subst k
    have same : P527L2670S17O0.box = b := Option.some.inj (sourceP527L2670S17O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0038.rowP527L2670S17O0 p w inside
  · subst k
    have same : P527L2713S0O0.box = b := Option.some.inj (sourceP527L2713S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0038.rowP527L2713S0O0 p w inside
  · subst k
    have same : P527L2713S1O0.box = b := Option.some.inj (sourceP527L2713S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0038.rowP527L2713S1O0 p w inside
  · subst k
    have same : P527L2713S2O0.box = b := Option.some.inj (sourceP527L2713S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0038.rowP527L2713S2O0 p w inside
  · subst k
    have same : P527L2713S3O0.box = b := Option.some.inj (sourceP527L2713S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0038.rowP527L2713S3O0 p w inside
  · subst k
    have same : P527L2713S4O0.box = b := Option.some.inj (sourceP527L2713S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0038.rowP527L2713S4O0 p w inside
  · subst k
    have same : P527L2713S5O0.box = b := Option.some.inj (sourceP527L2713S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0038.rowP527L2713S5O0 p w inside
  · subst k
    have same : P527L2713S6O0.box = b := Option.some.inj (sourceP527L2713S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0038.rowP527L2713S6O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0527Block0038
