import Cloud.Route.Crop.AppliedLinksPart0768Block0102
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0102
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,27493,1,0),P768L27493S1O0.box),((768,27493,2,0),P768L27493S2O0.box),((768,27493,3,0),P768L27493S3O0.box),((768,27493,4,0),P768L27493S4O0.box),((768,27493,5,0),P768L27493S5O0.box),((768,27493,6,0),P768L27493S6O0.box),((768,27493,7,0),P768L27493S7O0.box),((768,27493,8,0),P768L27493S8O0.box),((768,27493,10,0),P768L27493S10O0.box),((768,27493,12,0),P768L27493S12O0.box),((768,27493,13,0),P768L27493S13O0.box),((768,27493,14,0),P768L27493S14O0.box),((768,27493,16,0),P768L27493S16O0.box),((768,27493,17,0),P768L27493S17O0.box),((768,27493,18,0),P768L27493S18O0.box),((768,27493,20,0),P768L27493S20O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L27493S1O0 : source (768,27493,1,0) = some P768L27493S1O0.box := by decide +kernel
theorem sourceP768L27493S2O0 : source (768,27493,2,0) = some P768L27493S2O0.box := by decide +kernel
theorem sourceP768L27493S3O0 : source (768,27493,3,0) = some P768L27493S3O0.box := by decide +kernel
theorem sourceP768L27493S4O0 : source (768,27493,4,0) = some P768L27493S4O0.box := by decide +kernel
theorem sourceP768L27493S5O0 : source (768,27493,5,0) = some P768L27493S5O0.box := by decide +kernel
theorem sourceP768L27493S6O0 : source (768,27493,6,0) = some P768L27493S6O0.box := by decide +kernel
theorem sourceP768L27493S7O0 : source (768,27493,7,0) = some P768L27493S7O0.box := by decide +kernel
theorem sourceP768L27493S8O0 : source (768,27493,8,0) = some P768L27493S8O0.box := by decide +kernel
theorem sourceP768L27493S10O0 : source (768,27493,10,0) = some P768L27493S10O0.box := by decide +kernel
theorem sourceP768L27493S12O0 : source (768,27493,12,0) = some P768L27493S12O0.box := by decide +kernel
theorem sourceP768L27493S13O0 : source (768,27493,13,0) = some P768L27493S13O0.box := by decide +kernel
theorem sourceP768L27493S14O0 : source (768,27493,14,0) = some P768L27493S14O0.box := by decide +kernel
theorem sourceP768L27493S16O0 : source (768,27493,16,0) = some P768L27493S16O0.box := by decide +kernel
theorem sourceP768L27493S17O0 : source (768,27493,17,0) = some P768L27493S17O0.box := by decide +kernel
theorem sourceP768L27493S18O0 : source (768,27493,18,0) = some P768L27493S18O0.box := by decide +kernel
theorem sourceP768L27493S20O0 : source (768,27493,20,0) = some P768L27493S20O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,27493,1,0) ∨ k = (768,27493,2,0) ∨ k = (768,27493,3,0) ∨ k = (768,27493,4,0) ∨ k = (768,27493,5,0) ∨ k = (768,27493,6,0) ∨ k = (768,27493,7,0) ∨ k = (768,27493,8,0) ∨ k = (768,27493,10,0) ∨ k = (768,27493,12,0) ∨ k = (768,27493,13,0) ∨ k = (768,27493,14,0) ∨ k = (768,27493,16,0) ∨ k = (768,27493,17,0) ∨ k = (768,27493,18,0) ∨ k = (768,27493,20,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L27493S1O0.box = b := Option.some.inj (sourceP768L27493S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0102.rowP768L27493S1O0 p w inside
  · subst k
    have same : P768L27493S2O0.box = b := Option.some.inj (sourceP768L27493S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0102.rowP768L27493S2O0 p w inside
  · subst k
    have same : P768L27493S3O0.box = b := Option.some.inj (sourceP768L27493S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0102.rowP768L27493S3O0 p w inside
  · subst k
    have same : P768L27493S4O0.box = b := Option.some.inj (sourceP768L27493S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0102.rowP768L27493S4O0 p w inside
  · subst k
    have same : P768L27493S5O0.box = b := Option.some.inj (sourceP768L27493S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0102.rowP768L27493S5O0 p w inside
  · subst k
    have same : P768L27493S6O0.box = b := Option.some.inj (sourceP768L27493S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0102.rowP768L27493S6O0 p w inside
  · subst k
    have same : P768L27493S7O0.box = b := Option.some.inj (sourceP768L27493S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0102.rowP768L27493S7O0 p w inside
  · subst k
    have same : P768L27493S8O0.box = b := Option.some.inj (sourceP768L27493S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0102.rowP768L27493S8O0 p w inside
  · subst k
    have same : P768L27493S10O0.box = b := Option.some.inj (sourceP768L27493S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0102.rowP768L27493S10O0 p w inside
  · subst k
    have same : P768L27493S12O0.box = b := Option.some.inj (sourceP768L27493S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0102.rowP768L27493S12O0 p w inside
  · subst k
    have same : P768L27493S13O0.box = b := Option.some.inj (sourceP768L27493S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0102.rowP768L27493S13O0 p w inside
  · subst k
    have same : P768L27493S14O0.box = b := Option.some.inj (sourceP768L27493S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0102.rowP768L27493S14O0 p w inside
  · subst k
    have same : P768L27493S16O0.box = b := Option.some.inj (sourceP768L27493S16O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0102.rowP768L27493S16O0 p w inside
  · subst k
    have same : P768L27493S17O0.box = b := Option.some.inj (sourceP768L27493S17O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0102.rowP768L27493S17O0 p w inside
  · subst k
    have same : P768L27493S18O0.box = b := Option.some.inj (sourceP768L27493S18O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0102.rowP768L27493S18O0 p w inside
  · subst k
    have same : P768L27493S20O0.box = b := Option.some.inj (sourceP768L27493S20O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0102.rowP768L27493S20O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0102
