import Cloud.Route.Crop.AppliedLinksPart0768Block0134
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0134
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,27584,5,0),P768L27584S5O0.box),((768,27584,6,0),P768L27584S6O0.box),((768,27584,7,0),P768L27584S7O0.box),((768,27584,9,0),P768L27584S9O0.box),((768,27584,10,0),P768L27584S10O0.box),((768,27584,12,0),P768L27584S12O0.box),((768,27584,13,0),P768L27584S13O0.box),((768,27584,14,0),P768L27584S14O0.box),((768,27584,15,0),P768L27584S15O0.box),((768,27584,16,0),P768L27584S16O0.box),((768,27584,17,0),P768L27584S17O0.box),((768,27584,19,0),P768L27584S19O0.box),((768,27584,20,0),P768L27584S20O0.box),((768,27584,21,0),P768L27584S21O0.box),((768,27584,24,0),P768L27584S24O0.box),((768,27584,25,0),P768L27584S25O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L27584S5O0 : source (768,27584,5,0) = some P768L27584S5O0.box := by decide +kernel
theorem sourceP768L27584S6O0 : source (768,27584,6,0) = some P768L27584S6O0.box := by decide +kernel
theorem sourceP768L27584S7O0 : source (768,27584,7,0) = some P768L27584S7O0.box := by decide +kernel
theorem sourceP768L27584S9O0 : source (768,27584,9,0) = some P768L27584S9O0.box := by decide +kernel
theorem sourceP768L27584S10O0 : source (768,27584,10,0) = some P768L27584S10O0.box := by decide +kernel
theorem sourceP768L27584S12O0 : source (768,27584,12,0) = some P768L27584S12O0.box := by decide +kernel
theorem sourceP768L27584S13O0 : source (768,27584,13,0) = some P768L27584S13O0.box := by decide +kernel
theorem sourceP768L27584S14O0 : source (768,27584,14,0) = some P768L27584S14O0.box := by decide +kernel
theorem sourceP768L27584S15O0 : source (768,27584,15,0) = some P768L27584S15O0.box := by decide +kernel
theorem sourceP768L27584S16O0 : source (768,27584,16,0) = some P768L27584S16O0.box := by decide +kernel
theorem sourceP768L27584S17O0 : source (768,27584,17,0) = some P768L27584S17O0.box := by decide +kernel
theorem sourceP768L27584S19O0 : source (768,27584,19,0) = some P768L27584S19O0.box := by decide +kernel
theorem sourceP768L27584S20O0 : source (768,27584,20,0) = some P768L27584S20O0.box := by decide +kernel
theorem sourceP768L27584S21O0 : source (768,27584,21,0) = some P768L27584S21O0.box := by decide +kernel
theorem sourceP768L27584S24O0 : source (768,27584,24,0) = some P768L27584S24O0.box := by decide +kernel
theorem sourceP768L27584S25O0 : source (768,27584,25,0) = some P768L27584S25O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,27584,5,0) ∨ k = (768,27584,6,0) ∨ k = (768,27584,7,0) ∨ k = (768,27584,9,0) ∨ k = (768,27584,10,0) ∨ k = (768,27584,12,0) ∨ k = (768,27584,13,0) ∨ k = (768,27584,14,0) ∨ k = (768,27584,15,0) ∨ k = (768,27584,16,0) ∨ k = (768,27584,17,0) ∨ k = (768,27584,19,0) ∨ k = (768,27584,20,0) ∨ k = (768,27584,21,0) ∨ k = (768,27584,24,0) ∨ k = (768,27584,25,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L27584S5O0.box = b := Option.some.inj (sourceP768L27584S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0134.rowP768L27584S5O0 p w inside
  · subst k
    have same : P768L27584S6O0.box = b := Option.some.inj (sourceP768L27584S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0134.rowP768L27584S6O0 p w inside
  · subst k
    have same : P768L27584S7O0.box = b := Option.some.inj (sourceP768L27584S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0134.rowP768L27584S7O0 p w inside
  · subst k
    have same : P768L27584S9O0.box = b := Option.some.inj (sourceP768L27584S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0134.rowP768L27584S9O0 p w inside
  · subst k
    have same : P768L27584S10O0.box = b := Option.some.inj (sourceP768L27584S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0134.rowP768L27584S10O0 p w inside
  · subst k
    have same : P768L27584S12O0.box = b := Option.some.inj (sourceP768L27584S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0134.rowP768L27584S12O0 p w inside
  · subst k
    have same : P768L27584S13O0.box = b := Option.some.inj (sourceP768L27584S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0134.rowP768L27584S13O0 p w inside
  · subst k
    have same : P768L27584S14O0.box = b := Option.some.inj (sourceP768L27584S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0134.rowP768L27584S14O0 p w inside
  · subst k
    have same : P768L27584S15O0.box = b := Option.some.inj (sourceP768L27584S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0134.rowP768L27584S15O0 p w inside
  · subst k
    have same : P768L27584S16O0.box = b := Option.some.inj (sourceP768L27584S16O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0134.rowP768L27584S16O0 p w inside
  · subst k
    have same : P768L27584S17O0.box = b := Option.some.inj (sourceP768L27584S17O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0134.rowP768L27584S17O0 p w inside
  · subst k
    have same : P768L27584S19O0.box = b := Option.some.inj (sourceP768L27584S19O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0134.rowP768L27584S19O0 p w inside
  · subst k
    have same : P768L27584S20O0.box = b := Option.some.inj (sourceP768L27584S20O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0134.rowP768L27584S20O0 p w inside
  · subst k
    have same : P768L27584S21O0.box = b := Option.some.inj (sourceP768L27584S21O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0134.rowP768L27584S21O0 p w inside
  · subst k
    have same : P768L27584S24O0.box = b := Option.some.inj (sourceP768L27584S24O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0134.rowP768L27584S24O0 p w inside
  · subst k
    have same : P768L27584S25O0.box = b := Option.some.inj (sourceP768L27584S25O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0134.rowP768L27584S25O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0134
