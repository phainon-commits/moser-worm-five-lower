import Cloud.Route.Crop.AppliedLinksPart0768Block0078
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0078
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,26959,4,0),P768L26959S4O0.box),((768,26959,5,0),P768L26959S5O0.box),((768,26959,6,0),P768L26959S6O0.box),((768,26959,7,0),P768L26959S7O0.box),((768,26960,7,0),P768L26960S7O0.box),((768,26960,10,0),P768L26960S10O0.box),((768,26963,2,0),P768L26963S2O0.box),((768,26963,10,0),P768L26963S10O0.box),((768,26963,11,0),P768L26963S11O0.box),((768,26963,13,0),P768L26963S13O0.box),((768,26973,2,0),P768L26973S2O0.box),((768,26973,6,0),P768L26973S6O0.box),((768,26973,12,0),P768L26973S12O0.box),((768,26973,13,0),P768L26973S13O0.box),((768,26973,15,0),P768L26973S15O0.box),((768,26973,16,0),P768L26973S16O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L26959S4O0 : source (768,26959,4,0) = some P768L26959S4O0.box := by decide +kernel
theorem sourceP768L26959S5O0 : source (768,26959,5,0) = some P768L26959S5O0.box := by decide +kernel
theorem sourceP768L26959S6O0 : source (768,26959,6,0) = some P768L26959S6O0.box := by decide +kernel
theorem sourceP768L26959S7O0 : source (768,26959,7,0) = some P768L26959S7O0.box := by decide +kernel
theorem sourceP768L26960S7O0 : source (768,26960,7,0) = some P768L26960S7O0.box := by decide +kernel
theorem sourceP768L26960S10O0 : source (768,26960,10,0) = some P768L26960S10O0.box := by decide +kernel
theorem sourceP768L26963S2O0 : source (768,26963,2,0) = some P768L26963S2O0.box := by decide +kernel
theorem sourceP768L26963S10O0 : source (768,26963,10,0) = some P768L26963S10O0.box := by decide +kernel
theorem sourceP768L26963S11O0 : source (768,26963,11,0) = some P768L26963S11O0.box := by decide +kernel
theorem sourceP768L26963S13O0 : source (768,26963,13,0) = some P768L26963S13O0.box := by decide +kernel
theorem sourceP768L26973S2O0 : source (768,26973,2,0) = some P768L26973S2O0.box := by decide +kernel
theorem sourceP768L26973S6O0 : source (768,26973,6,0) = some P768L26973S6O0.box := by decide +kernel
theorem sourceP768L26973S12O0 : source (768,26973,12,0) = some P768L26973S12O0.box := by decide +kernel
theorem sourceP768L26973S13O0 : source (768,26973,13,0) = some P768L26973S13O0.box := by decide +kernel
theorem sourceP768L26973S15O0 : source (768,26973,15,0) = some P768L26973S15O0.box := by decide +kernel
theorem sourceP768L26973S16O0 : source (768,26973,16,0) = some P768L26973S16O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,26959,4,0) ∨ k = (768,26959,5,0) ∨ k = (768,26959,6,0) ∨ k = (768,26959,7,0) ∨ k = (768,26960,7,0) ∨ k = (768,26960,10,0) ∨ k = (768,26963,2,0) ∨ k = (768,26963,10,0) ∨ k = (768,26963,11,0) ∨ k = (768,26963,13,0) ∨ k = (768,26973,2,0) ∨ k = (768,26973,6,0) ∨ k = (768,26973,12,0) ∨ k = (768,26973,13,0) ∨ k = (768,26973,15,0) ∨ k = (768,26973,16,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L26959S4O0.box = b := Option.some.inj (sourceP768L26959S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0078.rowP768L26959S4O0 p w inside
  · subst k
    have same : P768L26959S5O0.box = b := Option.some.inj (sourceP768L26959S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0078.rowP768L26959S5O0 p w inside
  · subst k
    have same : P768L26959S6O0.box = b := Option.some.inj (sourceP768L26959S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0078.rowP768L26959S6O0 p w inside
  · subst k
    have same : P768L26959S7O0.box = b := Option.some.inj (sourceP768L26959S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0078.rowP768L26959S7O0 p w inside
  · subst k
    have same : P768L26960S7O0.box = b := Option.some.inj (sourceP768L26960S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0078.rowP768L26960S7O0 p w inside
  · subst k
    have same : P768L26960S10O0.box = b := Option.some.inj (sourceP768L26960S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0078.rowP768L26960S10O0 p w inside
  · subst k
    have same : P768L26963S2O0.box = b := Option.some.inj (sourceP768L26963S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0078.rowP768L26963S2O0 p w inside
  · subst k
    have same : P768L26963S10O0.box = b := Option.some.inj (sourceP768L26963S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0078.rowP768L26963S10O0 p w inside
  · subst k
    have same : P768L26963S11O0.box = b := Option.some.inj (sourceP768L26963S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0078.rowP768L26963S11O0 p w inside
  · subst k
    have same : P768L26963S13O0.box = b := Option.some.inj (sourceP768L26963S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0078.rowP768L26963S13O0 p w inside
  · subst k
    have same : P768L26973S2O0.box = b := Option.some.inj (sourceP768L26973S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0078.rowP768L26973S2O0 p w inside
  · subst k
    have same : P768L26973S6O0.box = b := Option.some.inj (sourceP768L26973S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0078.rowP768L26973S6O0 p w inside
  · subst k
    have same : P768L26973S12O0.box = b := Option.some.inj (sourceP768L26973S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0078.rowP768L26973S12O0 p w inside
  · subst k
    have same : P768L26973S13O0.box = b := Option.some.inj (sourceP768L26973S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0078.rowP768L26973S13O0 p w inside
  · subst k
    have same : P768L26973S15O0.box = b := Option.some.inj (sourceP768L26973S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0078.rowP768L26973S15O0 p w inside
  · subst k
    have same : P768L26973S16O0.box = b := Option.some.inj (sourceP768L26973S16O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0078.rowP768L26973S16O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0078
