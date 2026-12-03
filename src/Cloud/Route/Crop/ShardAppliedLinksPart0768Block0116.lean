import Cloud.Route.Crop.AppliedLinksPart0768Block0116
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0116
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,27536,3,0),P768L27536S3O0.box),((768,27536,4,0),P768L27536S4O0.box),((768,27536,5,0),P768L27536S5O0.box),((768,27536,6,0),P768L27536S6O0.box),((768,27536,7,0),P768L27536S7O0.box),((768,27536,8,0),P768L27536S8O0.box),((768,27536,9,0),P768L27536S9O0.box),((768,27536,10,0),P768L27536S10O0.box),((768,27536,11,0),P768L27536S11O0.box),((768,27536,12,0),P768L27536S12O0.box),((768,27536,16,0),P768L27536S16O0.box),((768,27536,17,0),P768L27536S17O0.box),((768,27536,20,0),P768L27536S20O0.box),((768,27536,24,0),P768L27536S24O0.box),((768,27536,27,0),P768L27536S27O0.box),((768,27536,28,0),P768L27536S28O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L27536S3O0 : source (768,27536,3,0) = some P768L27536S3O0.box := by decide +kernel
theorem sourceP768L27536S4O0 : source (768,27536,4,0) = some P768L27536S4O0.box := by decide +kernel
theorem sourceP768L27536S5O0 : source (768,27536,5,0) = some P768L27536S5O0.box := by decide +kernel
theorem sourceP768L27536S6O0 : source (768,27536,6,0) = some P768L27536S6O0.box := by decide +kernel
theorem sourceP768L27536S7O0 : source (768,27536,7,0) = some P768L27536S7O0.box := by decide +kernel
theorem sourceP768L27536S8O0 : source (768,27536,8,0) = some P768L27536S8O0.box := by decide +kernel
theorem sourceP768L27536S9O0 : source (768,27536,9,0) = some P768L27536S9O0.box := by decide +kernel
theorem sourceP768L27536S10O0 : source (768,27536,10,0) = some P768L27536S10O0.box := by decide +kernel
theorem sourceP768L27536S11O0 : source (768,27536,11,0) = some P768L27536S11O0.box := by decide +kernel
theorem sourceP768L27536S12O0 : source (768,27536,12,0) = some P768L27536S12O0.box := by decide +kernel
theorem sourceP768L27536S16O0 : source (768,27536,16,0) = some P768L27536S16O0.box := by decide +kernel
theorem sourceP768L27536S17O0 : source (768,27536,17,0) = some P768L27536S17O0.box := by decide +kernel
theorem sourceP768L27536S20O0 : source (768,27536,20,0) = some P768L27536S20O0.box := by decide +kernel
theorem sourceP768L27536S24O0 : source (768,27536,24,0) = some P768L27536S24O0.box := by decide +kernel
theorem sourceP768L27536S27O0 : source (768,27536,27,0) = some P768L27536S27O0.box := by decide +kernel
theorem sourceP768L27536S28O0 : source (768,27536,28,0) = some P768L27536S28O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,27536,3,0) ∨ k = (768,27536,4,0) ∨ k = (768,27536,5,0) ∨ k = (768,27536,6,0) ∨ k = (768,27536,7,0) ∨ k = (768,27536,8,0) ∨ k = (768,27536,9,0) ∨ k = (768,27536,10,0) ∨ k = (768,27536,11,0) ∨ k = (768,27536,12,0) ∨ k = (768,27536,16,0) ∨ k = (768,27536,17,0) ∨ k = (768,27536,20,0) ∨ k = (768,27536,24,0) ∨ k = (768,27536,27,0) ∨ k = (768,27536,28,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L27536S3O0.box = b := Option.some.inj (sourceP768L27536S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0116.rowP768L27536S3O0 p w inside
  · subst k
    have same : P768L27536S4O0.box = b := Option.some.inj (sourceP768L27536S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0116.rowP768L27536S4O0 p w inside
  · subst k
    have same : P768L27536S5O0.box = b := Option.some.inj (sourceP768L27536S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0116.rowP768L27536S5O0 p w inside
  · subst k
    have same : P768L27536S6O0.box = b := Option.some.inj (sourceP768L27536S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0116.rowP768L27536S6O0 p w inside
  · subst k
    have same : P768L27536S7O0.box = b := Option.some.inj (sourceP768L27536S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0116.rowP768L27536S7O0 p w inside
  · subst k
    have same : P768L27536S8O0.box = b := Option.some.inj (sourceP768L27536S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0116.rowP768L27536S8O0 p w inside
  · subst k
    have same : P768L27536S9O0.box = b := Option.some.inj (sourceP768L27536S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0116.rowP768L27536S9O0 p w inside
  · subst k
    have same : P768L27536S10O0.box = b := Option.some.inj (sourceP768L27536S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0116.rowP768L27536S10O0 p w inside
  · subst k
    have same : P768L27536S11O0.box = b := Option.some.inj (sourceP768L27536S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0116.rowP768L27536S11O0 p w inside
  · subst k
    have same : P768L27536S12O0.box = b := Option.some.inj (sourceP768L27536S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0116.rowP768L27536S12O0 p w inside
  · subst k
    have same : P768L27536S16O0.box = b := Option.some.inj (sourceP768L27536S16O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0116.rowP768L27536S16O0 p w inside
  · subst k
    have same : P768L27536S17O0.box = b := Option.some.inj (sourceP768L27536S17O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0116.rowP768L27536S17O0 p w inside
  · subst k
    have same : P768L27536S20O0.box = b := Option.some.inj (sourceP768L27536S20O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0116.rowP768L27536S20O0 p w inside
  · subst k
    have same : P768L27536S24O0.box = b := Option.some.inj (sourceP768L27536S24O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0116.rowP768L27536S24O0 p w inside
  · subst k
    have same : P768L27536S27O0.box = b := Option.some.inj (sourceP768L27536S27O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0116.rowP768L27536S27O0 p w inside
  · subst k
    have same : P768L27536S28O0.box = b := Option.some.inj (sourceP768L27536S28O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0116.rowP768L27536S28O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0116
