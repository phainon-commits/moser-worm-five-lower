import Cloud.Route.Crop.AppliedLinksPart0527Block0052
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0527Block0052
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((527,4389,0,0),P527L4389S0O0.box),((527,4389,1,0),P527L4389S1O0.box),((527,4389,2,0),P527L4389S2O0.box),((527,4389,3,0),P527L4389S3O0.box),((527,4389,4,0),P527L4389S4O0.box),((527,4389,5,0),P527L4389S5O0.box),((527,4389,6,0),P527L4389S6O0.box),((527,4389,7,0),P527L4389S7O0.box),((527,4389,8,0),P527L4389S8O0.box),((527,4389,10,0),P527L4389S10O0.box),((527,4389,11,0),P527L4389S11O0.box),((527,4389,12,0),P527L4389S12O0.box),((527,4389,13,0),P527L4389S13O0.box),((527,4389,14,0),P527L4389S14O0.box),((527,4389,15,0),P527L4389S15O0.box),((527,4389,18,0),P527L4389S18O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP527L4389S0O0 : source (527,4389,0,0) = some P527L4389S0O0.box := by decide +kernel
theorem sourceP527L4389S1O0 : source (527,4389,1,0) = some P527L4389S1O0.box := by decide +kernel
theorem sourceP527L4389S2O0 : source (527,4389,2,0) = some P527L4389S2O0.box := by decide +kernel
theorem sourceP527L4389S3O0 : source (527,4389,3,0) = some P527L4389S3O0.box := by decide +kernel
theorem sourceP527L4389S4O0 : source (527,4389,4,0) = some P527L4389S4O0.box := by decide +kernel
theorem sourceP527L4389S5O0 : source (527,4389,5,0) = some P527L4389S5O0.box := by decide +kernel
theorem sourceP527L4389S6O0 : source (527,4389,6,0) = some P527L4389S6O0.box := by decide +kernel
theorem sourceP527L4389S7O0 : source (527,4389,7,0) = some P527L4389S7O0.box := by decide +kernel
theorem sourceP527L4389S8O0 : source (527,4389,8,0) = some P527L4389S8O0.box := by decide +kernel
theorem sourceP527L4389S10O0 : source (527,4389,10,0) = some P527L4389S10O0.box := by decide +kernel
theorem sourceP527L4389S11O0 : source (527,4389,11,0) = some P527L4389S11O0.box := by decide +kernel
theorem sourceP527L4389S12O0 : source (527,4389,12,0) = some P527L4389S12O0.box := by decide +kernel
theorem sourceP527L4389S13O0 : source (527,4389,13,0) = some P527L4389S13O0.box := by decide +kernel
theorem sourceP527L4389S14O0 : source (527,4389,14,0) = some P527L4389S14O0.box := by decide +kernel
theorem sourceP527L4389S15O0 : source (527,4389,15,0) = some P527L4389S15O0.box := by decide +kernel
theorem sourceP527L4389S18O0 : source (527,4389,18,0) = some P527L4389S18O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (527,4389,0,0) ∨ k = (527,4389,1,0) ∨ k = (527,4389,2,0) ∨ k = (527,4389,3,0) ∨ k = (527,4389,4,0) ∨ k = (527,4389,5,0) ∨ k = (527,4389,6,0) ∨ k = (527,4389,7,0) ∨ k = (527,4389,8,0) ∨ k = (527,4389,10,0) ∨ k = (527,4389,11,0) ∨ k = (527,4389,12,0) ∨ k = (527,4389,13,0) ∨ k = (527,4389,14,0) ∨ k = (527,4389,15,0) ∨ k = (527,4389,18,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0527.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P527L4389S0O0.box = b := Option.some.inj (sourceP527L4389S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0052.rowP527L4389S0O0 p w inside
  · subst k
    have same : P527L4389S1O0.box = b := Option.some.inj (sourceP527L4389S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0052.rowP527L4389S1O0 p w inside
  · subst k
    have same : P527L4389S2O0.box = b := Option.some.inj (sourceP527L4389S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0052.rowP527L4389S2O0 p w inside
  · subst k
    have same : P527L4389S3O0.box = b := Option.some.inj (sourceP527L4389S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0052.rowP527L4389S3O0 p w inside
  · subst k
    have same : P527L4389S4O0.box = b := Option.some.inj (sourceP527L4389S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0052.rowP527L4389S4O0 p w inside
  · subst k
    have same : P527L4389S5O0.box = b := Option.some.inj (sourceP527L4389S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0052.rowP527L4389S5O0 p w inside
  · subst k
    have same : P527L4389S6O0.box = b := Option.some.inj (sourceP527L4389S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0052.rowP527L4389S6O0 p w inside
  · subst k
    have same : P527L4389S7O0.box = b := Option.some.inj (sourceP527L4389S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0052.rowP527L4389S7O0 p w inside
  · subst k
    have same : P527L4389S8O0.box = b := Option.some.inj (sourceP527L4389S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0052.rowP527L4389S8O0 p w inside
  · subst k
    have same : P527L4389S10O0.box = b := Option.some.inj (sourceP527L4389S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0052.rowP527L4389S10O0 p w inside
  · subst k
    have same : P527L4389S11O0.box = b := Option.some.inj (sourceP527L4389S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0052.rowP527L4389S11O0 p w inside
  · subst k
    have same : P527L4389S12O0.box = b := Option.some.inj (sourceP527L4389S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0052.rowP527L4389S12O0 p w inside
  · subst k
    have same : P527L4389S13O0.box = b := Option.some.inj (sourceP527L4389S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0052.rowP527L4389S13O0 p w inside
  · subst k
    have same : P527L4389S14O0.box = b := Option.some.inj (sourceP527L4389S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0052.rowP527L4389S14O0 p w inside
  · subst k
    have same : P527L4389S15O0.box = b := Option.some.inj (sourceP527L4389S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0052.rowP527L4389S15O0 p w inside
  · subst k
    have same : P527L4389S18O0.box = b := Option.some.inj (sourceP527L4389S18O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0052.rowP527L4389S18O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0527Block0052
