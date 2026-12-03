import Cloud.Route.Crop.AppliedLinksPart0382Block0017
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0382Block0017
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((382,9750,2,0),P382L9750S2O0.box),((382,9750,3,0),P382L9750S3O0.box),((382,9750,4,0),P382L9750S4O0.box),((382,9750,5,0),P382L9750S5O0.box),((382,9750,6,0),P382L9750S6O0.box),((382,9750,7,0),P382L9750S7O0.box),((382,9750,8,0),P382L9750S8O0.box),((382,9750,9,0),P382L9750S9O0.box),((382,9750,10,0),P382L9750S10O0.box),((382,9750,11,0),P382L9750S11O0.box),((382,9750,12,0),P382L9750S12O0.box),((382,9750,13,0),P382L9750S13O0.box),((382,9750,14,0),P382L9750S14O0.box),((382,9750,15,0),P382L9750S15O0.box),((382,9750,16,0),P382L9750S16O0.box),((382,9750,17,0),P382L9750S17O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP382L9750S2O0 : source (382,9750,2,0) = some P382L9750S2O0.box := by decide +kernel
theorem sourceP382L9750S3O0 : source (382,9750,3,0) = some P382L9750S3O0.box := by decide +kernel
theorem sourceP382L9750S4O0 : source (382,9750,4,0) = some P382L9750S4O0.box := by decide +kernel
theorem sourceP382L9750S5O0 : source (382,9750,5,0) = some P382L9750S5O0.box := by decide +kernel
theorem sourceP382L9750S6O0 : source (382,9750,6,0) = some P382L9750S6O0.box := by decide +kernel
theorem sourceP382L9750S7O0 : source (382,9750,7,0) = some P382L9750S7O0.box := by decide +kernel
theorem sourceP382L9750S8O0 : source (382,9750,8,0) = some P382L9750S8O0.box := by decide +kernel
theorem sourceP382L9750S9O0 : source (382,9750,9,0) = some P382L9750S9O0.box := by decide +kernel
theorem sourceP382L9750S10O0 : source (382,9750,10,0) = some P382L9750S10O0.box := by decide +kernel
theorem sourceP382L9750S11O0 : source (382,9750,11,0) = some P382L9750S11O0.box := by decide +kernel
theorem sourceP382L9750S12O0 : source (382,9750,12,0) = some P382L9750S12O0.box := by decide +kernel
theorem sourceP382L9750S13O0 : source (382,9750,13,0) = some P382L9750S13O0.box := by decide +kernel
theorem sourceP382L9750S14O0 : source (382,9750,14,0) = some P382L9750S14O0.box := by decide +kernel
theorem sourceP382L9750S15O0 : source (382,9750,15,0) = some P382L9750S15O0.box := by decide +kernel
theorem sourceP382L9750S16O0 : source (382,9750,16,0) = some P382L9750S16O0.box := by decide +kernel
theorem sourceP382L9750S17O0 : source (382,9750,17,0) = some P382L9750S17O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (382,9750,2,0) ∨ k = (382,9750,3,0) ∨ k = (382,9750,4,0) ∨ k = (382,9750,5,0) ∨ k = (382,9750,6,0) ∨ k = (382,9750,7,0) ∨ k = (382,9750,8,0) ∨ k = (382,9750,9,0) ∨ k = (382,9750,10,0) ∨ k = (382,9750,11,0) ∨ k = (382,9750,12,0) ∨ k = (382,9750,13,0) ∨ k = (382,9750,14,0) ∨ k = (382,9750,15,0) ∨ k = (382,9750,16,0) ∨ k = (382,9750,17,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0382.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P382L9750S2O0.box = b := Option.some.inj (sourceP382L9750S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0017.rowP382L9750S2O0 p w inside
  · subst k
    have same : P382L9750S3O0.box = b := Option.some.inj (sourceP382L9750S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0017.rowP382L9750S3O0 p w inside
  · subst k
    have same : P382L9750S4O0.box = b := Option.some.inj (sourceP382L9750S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0017.rowP382L9750S4O0 p w inside
  · subst k
    have same : P382L9750S5O0.box = b := Option.some.inj (sourceP382L9750S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0017.rowP382L9750S5O0 p w inside
  · subst k
    have same : P382L9750S6O0.box = b := Option.some.inj (sourceP382L9750S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0017.rowP382L9750S6O0 p w inside
  · subst k
    have same : P382L9750S7O0.box = b := Option.some.inj (sourceP382L9750S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0017.rowP382L9750S7O0 p w inside
  · subst k
    have same : P382L9750S8O0.box = b := Option.some.inj (sourceP382L9750S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0017.rowP382L9750S8O0 p w inside
  · subst k
    have same : P382L9750S9O0.box = b := Option.some.inj (sourceP382L9750S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0017.rowP382L9750S9O0 p w inside
  · subst k
    have same : P382L9750S10O0.box = b := Option.some.inj (sourceP382L9750S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0017.rowP382L9750S10O0 p w inside
  · subst k
    have same : P382L9750S11O0.box = b := Option.some.inj (sourceP382L9750S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0017.rowP382L9750S11O0 p w inside
  · subst k
    have same : P382L9750S12O0.box = b := Option.some.inj (sourceP382L9750S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0017.rowP382L9750S12O0 p w inside
  · subst k
    have same : P382L9750S13O0.box = b := Option.some.inj (sourceP382L9750S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0017.rowP382L9750S13O0 p w inside
  · subst k
    have same : P382L9750S14O0.box = b := Option.some.inj (sourceP382L9750S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0017.rowP382L9750S14O0 p w inside
  · subst k
    have same : P382L9750S15O0.box = b := Option.some.inj (sourceP382L9750S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0017.rowP382L9750S15O0 p w inside
  · subst k
    have same : P382L9750S16O0.box = b := Option.some.inj (sourceP382L9750S16O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0017.rowP382L9750S16O0 p w inside
  · subst k
    have same : P382L9750S17O0.box = b := Option.some.inj (sourceP382L9750S17O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0017.rowP382L9750S17O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0382Block0017
