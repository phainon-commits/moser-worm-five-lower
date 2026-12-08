import Cloud.Route.Crop.AppliedLinksPart0768Block0247
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0247
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,34328,9,0),P768L34328S9O0.box),((768,34328,12,0),P768L34328S12O0.box),((768,34328,13,0),P768L34328S13O0.box),((768,34328,14,0),P768L34328S14O0.box),((768,34328,15,0),P768L34328S15O0.box),((768,34328,16,0),P768L34328S16O0.box),((768,34328,17,0),P768L34328S17O0.box),((768,34328,18,0),P768L34328S18O0.box),((768,34328,19,0),P768L34328S19O0.box),((768,34328,20,0),P768L34328S20O0.box),((768,34328,21,0),P768L34328S21O0.box),((768,34328,22,0),P768L34328S22O0.box),((768,34328,27,0),P768L34328S27O0.box),((768,34328,28,0),P768L34328S28O0.box),((768,34328,29,0),P768L34328S29O0.box),((768,34328,30,0),P768L34328S30O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L34328S9O0 : source (768,34328,9,0) = some P768L34328S9O0.box := by decide +kernel
theorem sourceP768L34328S12O0 : source (768,34328,12,0) = some P768L34328S12O0.box := by decide +kernel
theorem sourceP768L34328S13O0 : source (768,34328,13,0) = some P768L34328S13O0.box := by decide +kernel
theorem sourceP768L34328S14O0 : source (768,34328,14,0) = some P768L34328S14O0.box := by decide +kernel
theorem sourceP768L34328S15O0 : source (768,34328,15,0) = some P768L34328S15O0.box := by decide +kernel
theorem sourceP768L34328S16O0 : source (768,34328,16,0) = some P768L34328S16O0.box := by decide +kernel
theorem sourceP768L34328S17O0 : source (768,34328,17,0) = some P768L34328S17O0.box := by decide +kernel
theorem sourceP768L34328S18O0 : source (768,34328,18,0) = some P768L34328S18O0.box := by decide +kernel
theorem sourceP768L34328S19O0 : source (768,34328,19,0) = some P768L34328S19O0.box := by decide +kernel
theorem sourceP768L34328S20O0 : source (768,34328,20,0) = some P768L34328S20O0.box := by decide +kernel
theorem sourceP768L34328S21O0 : source (768,34328,21,0) = some P768L34328S21O0.box := by decide +kernel
theorem sourceP768L34328S22O0 : source (768,34328,22,0) = some P768L34328S22O0.box := by decide +kernel
theorem sourceP768L34328S27O0 : source (768,34328,27,0) = some P768L34328S27O0.box := by decide +kernel
theorem sourceP768L34328S28O0 : source (768,34328,28,0) = some P768L34328S28O0.box := by decide +kernel
theorem sourceP768L34328S29O0 : source (768,34328,29,0) = some P768L34328S29O0.box := by decide +kernel
theorem sourceP768L34328S30O0 : source (768,34328,30,0) = some P768L34328S30O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,34328,9,0) ∨ k = (768,34328,12,0) ∨ k = (768,34328,13,0) ∨ k = (768,34328,14,0) ∨ k = (768,34328,15,0) ∨ k = (768,34328,16,0) ∨ k = (768,34328,17,0) ∨ k = (768,34328,18,0) ∨ k = (768,34328,19,0) ∨ k = (768,34328,20,0) ∨ k = (768,34328,21,0) ∨ k = (768,34328,22,0) ∨ k = (768,34328,27,0) ∨ k = (768,34328,28,0) ∨ k = (768,34328,29,0) ∨ k = (768,34328,30,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L34328S9O0.box = b := Option.some.inj (sourceP768L34328S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0247.rowP768L34328S9O0 p w inside
  · subst k
    have same : P768L34328S12O0.box = b := Option.some.inj (sourceP768L34328S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0247.rowP768L34328S12O0 p w inside
  · subst k
    have same : P768L34328S13O0.box = b := Option.some.inj (sourceP768L34328S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0247.rowP768L34328S13O0 p w inside
  · subst k
    have same : P768L34328S14O0.box = b := Option.some.inj (sourceP768L34328S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0247.rowP768L34328S14O0 p w inside
  · subst k
    have same : P768L34328S15O0.box = b := Option.some.inj (sourceP768L34328S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0247.rowP768L34328S15O0 p w inside
  · subst k
    have same : P768L34328S16O0.box = b := Option.some.inj (sourceP768L34328S16O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0247.rowP768L34328S16O0 p w inside
  · subst k
    have same : P768L34328S17O0.box = b := Option.some.inj (sourceP768L34328S17O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0247.rowP768L34328S17O0 p w inside
  · subst k
    have same : P768L34328S18O0.box = b := Option.some.inj (sourceP768L34328S18O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0247.rowP768L34328S18O0 p w inside
  · subst k
    have same : P768L34328S19O0.box = b := Option.some.inj (sourceP768L34328S19O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0247.rowP768L34328S19O0 p w inside
  · subst k
    have same : P768L34328S20O0.box = b := Option.some.inj (sourceP768L34328S20O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0247.rowP768L34328S20O0 p w inside
  · subst k
    have same : P768L34328S21O0.box = b := Option.some.inj (sourceP768L34328S21O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0247.rowP768L34328S21O0 p w inside
  · subst k
    have same : P768L34328S22O0.box = b := Option.some.inj (sourceP768L34328S22O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0247.rowP768L34328S22O0 p w inside
  · subst k
    have same : P768L34328S27O0.box = b := Option.some.inj (sourceP768L34328S27O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0247.rowP768L34328S27O0 p w inside
  · subst k
    have same : P768L34328S28O0.box = b := Option.some.inj (sourceP768L34328S28O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0247.rowP768L34328S28O0 p w inside
  · subst k
    have same : P768L34328S29O0.box = b := Option.some.inj (sourceP768L34328S29O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0247.rowP768L34328S29O0 p w inside
  · subst k
    have same : P768L34328S30O0.box = b := Option.some.inj (sourceP768L34328S30O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0247.rowP768L34328S30O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0247
