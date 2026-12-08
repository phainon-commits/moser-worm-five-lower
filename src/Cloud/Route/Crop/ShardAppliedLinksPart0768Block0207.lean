import Cloud.Route.Crop.AppliedLinksPart0768Block0207
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0207
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,29817,18,0),P768L29817S18O0.box),((768,29818,2,0),P768L29818S2O0.box),((768,29818,3,0),P768L29818S3O0.box),((768,29818,12,0),P768L29818S12O0.box),((768,29818,14,0),P768L29818S14O0.box),((768,29818,15,0),P768L29818S15O0.box),((768,29818,20,0),P768L29818S20O0.box),((768,29818,21,0),P768L29818S21O0.box),((768,29832,2,0),P768L29832S2O0.box),((768,29832,14,0),P768L29832S14O0.box),((768,29832,15,0),P768L29832S15O0.box),((768,29832,16,0),P768L29832S16O0.box),((768,29843,4,0),P768L29843S4O0.box),((768,29856,11,0),P768L29856S11O0.box),((768,29856,12,0),P768L29856S12O0.box),((768,29856,13,0),P768L29856S13O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L29817S18O0 : source (768,29817,18,0) = some P768L29817S18O0.box := by decide +kernel
theorem sourceP768L29818S2O0 : source (768,29818,2,0) = some P768L29818S2O0.box := by decide +kernel
theorem sourceP768L29818S3O0 : source (768,29818,3,0) = some P768L29818S3O0.box := by decide +kernel
theorem sourceP768L29818S12O0 : source (768,29818,12,0) = some P768L29818S12O0.box := by decide +kernel
theorem sourceP768L29818S14O0 : source (768,29818,14,0) = some P768L29818S14O0.box := by decide +kernel
theorem sourceP768L29818S15O0 : source (768,29818,15,0) = some P768L29818S15O0.box := by decide +kernel
theorem sourceP768L29818S20O0 : source (768,29818,20,0) = some P768L29818S20O0.box := by decide +kernel
theorem sourceP768L29818S21O0 : source (768,29818,21,0) = some P768L29818S21O0.box := by decide +kernel
theorem sourceP768L29832S2O0 : source (768,29832,2,0) = some P768L29832S2O0.box := by decide +kernel
theorem sourceP768L29832S14O0 : source (768,29832,14,0) = some P768L29832S14O0.box := by decide +kernel
theorem sourceP768L29832S15O0 : source (768,29832,15,0) = some P768L29832S15O0.box := by decide +kernel
theorem sourceP768L29832S16O0 : source (768,29832,16,0) = some P768L29832S16O0.box := by decide +kernel
theorem sourceP768L29843S4O0 : source (768,29843,4,0) = some P768L29843S4O0.box := by decide +kernel
theorem sourceP768L29856S11O0 : source (768,29856,11,0) = some P768L29856S11O0.box := by decide +kernel
theorem sourceP768L29856S12O0 : source (768,29856,12,0) = some P768L29856S12O0.box := by decide +kernel
theorem sourceP768L29856S13O0 : source (768,29856,13,0) = some P768L29856S13O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,29817,18,0) ∨ k = (768,29818,2,0) ∨ k = (768,29818,3,0) ∨ k = (768,29818,12,0) ∨ k = (768,29818,14,0) ∨ k = (768,29818,15,0) ∨ k = (768,29818,20,0) ∨ k = (768,29818,21,0) ∨ k = (768,29832,2,0) ∨ k = (768,29832,14,0) ∨ k = (768,29832,15,0) ∨ k = (768,29832,16,0) ∨ k = (768,29843,4,0) ∨ k = (768,29856,11,0) ∨ k = (768,29856,12,0) ∨ k = (768,29856,13,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L29817S18O0.box = b := Option.some.inj (sourceP768L29817S18O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0207.rowP768L29817S18O0 p w inside
  · subst k
    have same : P768L29818S2O0.box = b := Option.some.inj (sourceP768L29818S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0207.rowP768L29818S2O0 p w inside
  · subst k
    have same : P768L29818S3O0.box = b := Option.some.inj (sourceP768L29818S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0207.rowP768L29818S3O0 p w inside
  · subst k
    have same : P768L29818S12O0.box = b := Option.some.inj (sourceP768L29818S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0207.rowP768L29818S12O0 p w inside
  · subst k
    have same : P768L29818S14O0.box = b := Option.some.inj (sourceP768L29818S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0207.rowP768L29818S14O0 p w inside
  · subst k
    have same : P768L29818S15O0.box = b := Option.some.inj (sourceP768L29818S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0207.rowP768L29818S15O0 p w inside
  · subst k
    have same : P768L29818S20O0.box = b := Option.some.inj (sourceP768L29818S20O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0207.rowP768L29818S20O0 p w inside
  · subst k
    have same : P768L29818S21O0.box = b := Option.some.inj (sourceP768L29818S21O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0207.rowP768L29818S21O0 p w inside
  · subst k
    have same : P768L29832S2O0.box = b := Option.some.inj (sourceP768L29832S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0207.rowP768L29832S2O0 p w inside
  · subst k
    have same : P768L29832S14O0.box = b := Option.some.inj (sourceP768L29832S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0207.rowP768L29832S14O0 p w inside
  · subst k
    have same : P768L29832S15O0.box = b := Option.some.inj (sourceP768L29832S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0207.rowP768L29832S15O0 p w inside
  · subst k
    have same : P768L29832S16O0.box = b := Option.some.inj (sourceP768L29832S16O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0207.rowP768L29832S16O0 p w inside
  · subst k
    have same : P768L29843S4O0.box = b := Option.some.inj (sourceP768L29843S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0207.rowP768L29843S4O0 p w inside
  · subst k
    have same : P768L29856S11O0.box = b := Option.some.inj (sourceP768L29856S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0207.rowP768L29856S11O0 p w inside
  · subst k
    have same : P768L29856S12O0.box = b := Option.some.inj (sourceP768L29856S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0207.rowP768L29856S12O0 p w inside
  · subst k
    have same : P768L29856S13O0.box = b := Option.some.inj (sourceP768L29856S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0207.rowP768L29856S13O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0207
