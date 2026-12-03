import Cloud.Route.Crop.AppliedLinksPart0768Block0122
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0122
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,27548,3,0),P768L27548S3O0.box),((768,27548,4,0),P768L27548S4O0.box),((768,27548,5,0),P768L27548S5O0.box),((768,27548,6,0),P768L27548S6O0.box),((768,27548,7,0),P768L27548S7O0.box),((768,27548,8,0),P768L27548S8O0.box),((768,27548,9,0),P768L27548S9O0.box),((768,27548,10,0),P768L27548S10O0.box),((768,27548,11,0),P768L27548S11O0.box),((768,27548,12,0),P768L27548S12O0.box),((768,27548,14,0),P768L27548S14O0.box),((768,27548,15,0),P768L27548S15O0.box),((768,27548,17,0),P768L27548S17O0.box),((768,27548,18,0),P768L27548S18O0.box),((768,27548,19,0),P768L27548S19O0.box),((768,27548,20,0),P768L27548S20O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L27548S3O0 : source (768,27548,3,0) = some P768L27548S3O0.box := by decide +kernel
theorem sourceP768L27548S4O0 : source (768,27548,4,0) = some P768L27548S4O0.box := by decide +kernel
theorem sourceP768L27548S5O0 : source (768,27548,5,0) = some P768L27548S5O0.box := by decide +kernel
theorem sourceP768L27548S6O0 : source (768,27548,6,0) = some P768L27548S6O0.box := by decide +kernel
theorem sourceP768L27548S7O0 : source (768,27548,7,0) = some P768L27548S7O0.box := by decide +kernel
theorem sourceP768L27548S8O0 : source (768,27548,8,0) = some P768L27548S8O0.box := by decide +kernel
theorem sourceP768L27548S9O0 : source (768,27548,9,0) = some P768L27548S9O0.box := by decide +kernel
theorem sourceP768L27548S10O0 : source (768,27548,10,0) = some P768L27548S10O0.box := by decide +kernel
theorem sourceP768L27548S11O0 : source (768,27548,11,0) = some P768L27548S11O0.box := by decide +kernel
theorem sourceP768L27548S12O0 : source (768,27548,12,0) = some P768L27548S12O0.box := by decide +kernel
theorem sourceP768L27548S14O0 : source (768,27548,14,0) = some P768L27548S14O0.box := by decide +kernel
theorem sourceP768L27548S15O0 : source (768,27548,15,0) = some P768L27548S15O0.box := by decide +kernel
theorem sourceP768L27548S17O0 : source (768,27548,17,0) = some P768L27548S17O0.box := by decide +kernel
theorem sourceP768L27548S18O0 : source (768,27548,18,0) = some P768L27548S18O0.box := by decide +kernel
theorem sourceP768L27548S19O0 : source (768,27548,19,0) = some P768L27548S19O0.box := by decide +kernel
theorem sourceP768L27548S20O0 : source (768,27548,20,0) = some P768L27548S20O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,27548,3,0) ∨ k = (768,27548,4,0) ∨ k = (768,27548,5,0) ∨ k = (768,27548,6,0) ∨ k = (768,27548,7,0) ∨ k = (768,27548,8,0) ∨ k = (768,27548,9,0) ∨ k = (768,27548,10,0) ∨ k = (768,27548,11,0) ∨ k = (768,27548,12,0) ∨ k = (768,27548,14,0) ∨ k = (768,27548,15,0) ∨ k = (768,27548,17,0) ∨ k = (768,27548,18,0) ∨ k = (768,27548,19,0) ∨ k = (768,27548,20,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L27548S3O0.box = b := Option.some.inj (sourceP768L27548S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0122.rowP768L27548S3O0 p w inside
  · subst k
    have same : P768L27548S4O0.box = b := Option.some.inj (sourceP768L27548S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0122.rowP768L27548S4O0 p w inside
  · subst k
    have same : P768L27548S5O0.box = b := Option.some.inj (sourceP768L27548S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0122.rowP768L27548S5O0 p w inside
  · subst k
    have same : P768L27548S6O0.box = b := Option.some.inj (sourceP768L27548S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0122.rowP768L27548S6O0 p w inside
  · subst k
    have same : P768L27548S7O0.box = b := Option.some.inj (sourceP768L27548S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0122.rowP768L27548S7O0 p w inside
  · subst k
    have same : P768L27548S8O0.box = b := Option.some.inj (sourceP768L27548S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0122.rowP768L27548S8O0 p w inside
  · subst k
    have same : P768L27548S9O0.box = b := Option.some.inj (sourceP768L27548S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0122.rowP768L27548S9O0 p w inside
  · subst k
    have same : P768L27548S10O0.box = b := Option.some.inj (sourceP768L27548S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0122.rowP768L27548S10O0 p w inside
  · subst k
    have same : P768L27548S11O0.box = b := Option.some.inj (sourceP768L27548S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0122.rowP768L27548S11O0 p w inside
  · subst k
    have same : P768L27548S12O0.box = b := Option.some.inj (sourceP768L27548S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0122.rowP768L27548S12O0 p w inside
  · subst k
    have same : P768L27548S14O0.box = b := Option.some.inj (sourceP768L27548S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0122.rowP768L27548S14O0 p w inside
  · subst k
    have same : P768L27548S15O0.box = b := Option.some.inj (sourceP768L27548S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0122.rowP768L27548S15O0 p w inside
  · subst k
    have same : P768L27548S17O0.box = b := Option.some.inj (sourceP768L27548S17O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0122.rowP768L27548S17O0 p w inside
  · subst k
    have same : P768L27548S18O0.box = b := Option.some.inj (sourceP768L27548S18O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0122.rowP768L27548S18O0 p w inside
  · subst k
    have same : P768L27548S19O0.box = b := Option.some.inj (sourceP768L27548S19O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0122.rowP768L27548S19O0 p w inside
  · subst k
    have same : P768L27548S20O0.box = b := Option.some.inj (sourceP768L27548S20O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0122.rowP768L27548S20O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0122
