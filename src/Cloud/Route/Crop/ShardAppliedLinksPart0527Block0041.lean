import Cloud.Route.Crop.AppliedLinksPart0527Block0041
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0527Block0041
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((527,2918,14,0),P527L2918S14O0.box),((527,2918,15,0),P527L2918S15O0.box),((527,2919,12,0),P527L2919S12O0.box),((527,2924,2,0),P527L2924S2O0.box),((527,2924,5,0),P527L2924S5O0.box),((527,2924,6,0),P527L2924S6O0.box),((527,2924,9,0),P527L2924S9O0.box),((527,2924,11,0),P527L2924S11O0.box),((527,2924,13,0),P527L2924S13O0.box),((527,2924,15,0),P527L2924S15O0.box),((527,2924,16,0),P527L2924S16O0.box),((527,2924,17,0),P527L2924S17O0.box),((527,2924,18,0),P527L2924S18O0.box),((527,2925,2,0),P527L2925S2O0.box),((527,2925,4,0),P527L2925S4O0.box),((527,2925,6,0),P527L2925S6O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP527L2918S14O0 : source (527,2918,14,0) = some P527L2918S14O0.box := by decide +kernel
theorem sourceP527L2918S15O0 : source (527,2918,15,0) = some P527L2918S15O0.box := by decide +kernel
theorem sourceP527L2919S12O0 : source (527,2919,12,0) = some P527L2919S12O0.box := by decide +kernel
theorem sourceP527L2924S2O0 : source (527,2924,2,0) = some P527L2924S2O0.box := by decide +kernel
theorem sourceP527L2924S5O0 : source (527,2924,5,0) = some P527L2924S5O0.box := by decide +kernel
theorem sourceP527L2924S6O0 : source (527,2924,6,0) = some P527L2924S6O0.box := by decide +kernel
theorem sourceP527L2924S9O0 : source (527,2924,9,0) = some P527L2924S9O0.box := by decide +kernel
theorem sourceP527L2924S11O0 : source (527,2924,11,0) = some P527L2924S11O0.box := by decide +kernel
theorem sourceP527L2924S13O0 : source (527,2924,13,0) = some P527L2924S13O0.box := by decide +kernel
theorem sourceP527L2924S15O0 : source (527,2924,15,0) = some P527L2924S15O0.box := by decide +kernel
theorem sourceP527L2924S16O0 : source (527,2924,16,0) = some P527L2924S16O0.box := by decide +kernel
theorem sourceP527L2924S17O0 : source (527,2924,17,0) = some P527L2924S17O0.box := by decide +kernel
theorem sourceP527L2924S18O0 : source (527,2924,18,0) = some P527L2924S18O0.box := by decide +kernel
theorem sourceP527L2925S2O0 : source (527,2925,2,0) = some P527L2925S2O0.box := by decide +kernel
theorem sourceP527L2925S4O0 : source (527,2925,4,0) = some P527L2925S4O0.box := by decide +kernel
theorem sourceP527L2925S6O0 : source (527,2925,6,0) = some P527L2925S6O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (527,2918,14,0) ∨ k = (527,2918,15,0) ∨ k = (527,2919,12,0) ∨ k = (527,2924,2,0) ∨ k = (527,2924,5,0) ∨ k = (527,2924,6,0) ∨ k = (527,2924,9,0) ∨ k = (527,2924,11,0) ∨ k = (527,2924,13,0) ∨ k = (527,2924,15,0) ∨ k = (527,2924,16,0) ∨ k = (527,2924,17,0) ∨ k = (527,2924,18,0) ∨ k = (527,2925,2,0) ∨ k = (527,2925,4,0) ∨ k = (527,2925,6,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0527.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P527L2918S14O0.box = b := Option.some.inj (sourceP527L2918S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0041.rowP527L2918S14O0 p w inside
  · subst k
    have same : P527L2918S15O0.box = b := Option.some.inj (sourceP527L2918S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0041.rowP527L2918S15O0 p w inside
  · subst k
    have same : P527L2919S12O0.box = b := Option.some.inj (sourceP527L2919S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0041.rowP527L2919S12O0 p w inside
  · subst k
    have same : P527L2924S2O0.box = b := Option.some.inj (sourceP527L2924S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0041.rowP527L2924S2O0 p w inside
  · subst k
    have same : P527L2924S5O0.box = b := Option.some.inj (sourceP527L2924S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0041.rowP527L2924S5O0 p w inside
  · subst k
    have same : P527L2924S6O0.box = b := Option.some.inj (sourceP527L2924S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0041.rowP527L2924S6O0 p w inside
  · subst k
    have same : P527L2924S9O0.box = b := Option.some.inj (sourceP527L2924S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0041.rowP527L2924S9O0 p w inside
  · subst k
    have same : P527L2924S11O0.box = b := Option.some.inj (sourceP527L2924S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0041.rowP527L2924S11O0 p w inside
  · subst k
    have same : P527L2924S13O0.box = b := Option.some.inj (sourceP527L2924S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0041.rowP527L2924S13O0 p w inside
  · subst k
    have same : P527L2924S15O0.box = b := Option.some.inj (sourceP527L2924S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0041.rowP527L2924S15O0 p w inside
  · subst k
    have same : P527L2924S16O0.box = b := Option.some.inj (sourceP527L2924S16O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0041.rowP527L2924S16O0 p w inside
  · subst k
    have same : P527L2924S17O0.box = b := Option.some.inj (sourceP527L2924S17O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0041.rowP527L2924S17O0 p w inside
  · subst k
    have same : P527L2924S18O0.box = b := Option.some.inj (sourceP527L2924S18O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0041.rowP527L2924S18O0 p w inside
  · subst k
    have same : P527L2925S2O0.box = b := Option.some.inj (sourceP527L2925S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0041.rowP527L2925S2O0 p w inside
  · subst k
    have same : P527L2925S4O0.box = b := Option.some.inj (sourceP527L2925S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0041.rowP527L2925S4O0 p w inside
  · subst k
    have same : P527L2925S6O0.box = b := Option.some.inj (sourceP527L2925S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0041.rowP527L2925S6O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0527Block0041
