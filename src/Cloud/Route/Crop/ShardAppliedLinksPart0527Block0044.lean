import Cloud.Route.Crop.AppliedLinksPart0527Block0044
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0527Block0044
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((527,3422,1,0),P527L3422S1O0.box),((527,3422,2,0),P527L3422S2O0.box),((527,3422,3,0),P527L3422S3O0.box),((527,3422,6,0),P527L3422S6O0.box),((527,3422,7,0),P527L3422S7O0.box),((527,3422,9,0),P527L3422S9O0.box),((527,3422,10,0),P527L3422S10O0.box),((527,3422,11,0),P527L3422S11O0.box),((527,3422,12,0),P527L3422S12O0.box),((527,3422,13,0),P527L3422S13O0.box),((527,3422,14,0),P527L3422S14O0.box),((527,3422,15,0),P527L3422S15O0.box),((527,3422,16,0),P527L3422S16O0.box),((527,3422,17,0),P527L3422S17O0.box),((527,3422,18,0),P527L3422S18O0.box),((527,3422,22,0),P527L3422S22O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP527L3422S1O0 : source (527,3422,1,0) = some P527L3422S1O0.box := by decide +kernel
theorem sourceP527L3422S2O0 : source (527,3422,2,0) = some P527L3422S2O0.box := by decide +kernel
theorem sourceP527L3422S3O0 : source (527,3422,3,0) = some P527L3422S3O0.box := by decide +kernel
theorem sourceP527L3422S6O0 : source (527,3422,6,0) = some P527L3422S6O0.box := by decide +kernel
theorem sourceP527L3422S7O0 : source (527,3422,7,0) = some P527L3422S7O0.box := by decide +kernel
theorem sourceP527L3422S9O0 : source (527,3422,9,0) = some P527L3422S9O0.box := by decide +kernel
theorem sourceP527L3422S10O0 : source (527,3422,10,0) = some P527L3422S10O0.box := by decide +kernel
theorem sourceP527L3422S11O0 : source (527,3422,11,0) = some P527L3422S11O0.box := by decide +kernel
theorem sourceP527L3422S12O0 : source (527,3422,12,0) = some P527L3422S12O0.box := by decide +kernel
theorem sourceP527L3422S13O0 : source (527,3422,13,0) = some P527L3422S13O0.box := by decide +kernel
theorem sourceP527L3422S14O0 : source (527,3422,14,0) = some P527L3422S14O0.box := by decide +kernel
theorem sourceP527L3422S15O0 : source (527,3422,15,0) = some P527L3422S15O0.box := by decide +kernel
theorem sourceP527L3422S16O0 : source (527,3422,16,0) = some P527L3422S16O0.box := by decide +kernel
theorem sourceP527L3422S17O0 : source (527,3422,17,0) = some P527L3422S17O0.box := by decide +kernel
theorem sourceP527L3422S18O0 : source (527,3422,18,0) = some P527L3422S18O0.box := by decide +kernel
theorem sourceP527L3422S22O0 : source (527,3422,22,0) = some P527L3422S22O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (527,3422,1,0) ∨ k = (527,3422,2,0) ∨ k = (527,3422,3,0) ∨ k = (527,3422,6,0) ∨ k = (527,3422,7,0) ∨ k = (527,3422,9,0) ∨ k = (527,3422,10,0) ∨ k = (527,3422,11,0) ∨ k = (527,3422,12,0) ∨ k = (527,3422,13,0) ∨ k = (527,3422,14,0) ∨ k = (527,3422,15,0) ∨ k = (527,3422,16,0) ∨ k = (527,3422,17,0) ∨ k = (527,3422,18,0) ∨ k = (527,3422,22,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0527.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P527L3422S1O0.box = b := Option.some.inj (sourceP527L3422S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0044.rowP527L3422S1O0 p w inside
  · subst k
    have same : P527L3422S2O0.box = b := Option.some.inj (sourceP527L3422S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0044.rowP527L3422S2O0 p w inside
  · subst k
    have same : P527L3422S3O0.box = b := Option.some.inj (sourceP527L3422S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0044.rowP527L3422S3O0 p w inside
  · subst k
    have same : P527L3422S6O0.box = b := Option.some.inj (sourceP527L3422S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0044.rowP527L3422S6O0 p w inside
  · subst k
    have same : P527L3422S7O0.box = b := Option.some.inj (sourceP527L3422S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0044.rowP527L3422S7O0 p w inside
  · subst k
    have same : P527L3422S9O0.box = b := Option.some.inj (sourceP527L3422S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0044.rowP527L3422S9O0 p w inside
  · subst k
    have same : P527L3422S10O0.box = b := Option.some.inj (sourceP527L3422S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0044.rowP527L3422S10O0 p w inside
  · subst k
    have same : P527L3422S11O0.box = b := Option.some.inj (sourceP527L3422S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0044.rowP527L3422S11O0 p w inside
  · subst k
    have same : P527L3422S12O0.box = b := Option.some.inj (sourceP527L3422S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0044.rowP527L3422S12O0 p w inside
  · subst k
    have same : P527L3422S13O0.box = b := Option.some.inj (sourceP527L3422S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0044.rowP527L3422S13O0 p w inside
  · subst k
    have same : P527L3422S14O0.box = b := Option.some.inj (sourceP527L3422S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0044.rowP527L3422S14O0 p w inside
  · subst k
    have same : P527L3422S15O0.box = b := Option.some.inj (sourceP527L3422S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0044.rowP527L3422S15O0 p w inside
  · subst k
    have same : P527L3422S16O0.box = b := Option.some.inj (sourceP527L3422S16O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0044.rowP527L3422S16O0 p w inside
  · subst k
    have same : P527L3422S17O0.box = b := Option.some.inj (sourceP527L3422S17O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0044.rowP527L3422S17O0 p w inside
  · subst k
    have same : P527L3422S18O0.box = b := Option.some.inj (sourceP527L3422S18O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0044.rowP527L3422S18O0 p w inside
  · subst k
    have same : P527L3422S22O0.box = b := Option.some.inj (sourceP527L3422S22O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0044.rowP527L3422S22O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0527Block0044
