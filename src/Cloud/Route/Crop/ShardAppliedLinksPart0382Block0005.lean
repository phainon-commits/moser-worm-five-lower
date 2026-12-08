import Cloud.Route.Crop.AppliedLinksPart0382Block0005
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0382Block0005
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((382,3711,14,0),P382L3711S14O0.box),((382,3711,15,0),P382L3711S15O0.box),((382,3711,16,0),P382L3711S16O0.box),((382,3711,17,0),P382L3711S17O0.box),((382,3712,2,0),P382L3712S2O0.box),((382,3712,3,0),P382L3712S3O0.box),((382,3712,10,0),P382L3712S10O0.box),((382,3712,11,0),P382L3712S11O0.box),((382,3712,12,0),P382L3712S12O0.box),((382,3712,14,0),P382L3712S14O0.box),((382,3712,15,0),P382L3712S15O0.box),((382,3712,18,0),P382L3712S18O0.box),((382,3713,15,0),P382L3713S15O0.box),((382,3713,16,0),P382L3713S16O0.box),((382,3713,17,0),P382L3713S17O0.box),((382,3713,18,0),P382L3713S18O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP382L3711S14O0 : source (382,3711,14,0) = some P382L3711S14O0.box := by decide +kernel
theorem sourceP382L3711S15O0 : source (382,3711,15,0) = some P382L3711S15O0.box := by decide +kernel
theorem sourceP382L3711S16O0 : source (382,3711,16,0) = some P382L3711S16O0.box := by decide +kernel
theorem sourceP382L3711S17O0 : source (382,3711,17,0) = some P382L3711S17O0.box := by decide +kernel
theorem sourceP382L3712S2O0 : source (382,3712,2,0) = some P382L3712S2O0.box := by decide +kernel
theorem sourceP382L3712S3O0 : source (382,3712,3,0) = some P382L3712S3O0.box := by decide +kernel
theorem sourceP382L3712S10O0 : source (382,3712,10,0) = some P382L3712S10O0.box := by decide +kernel
theorem sourceP382L3712S11O0 : source (382,3712,11,0) = some P382L3712S11O0.box := by decide +kernel
theorem sourceP382L3712S12O0 : source (382,3712,12,0) = some P382L3712S12O0.box := by decide +kernel
theorem sourceP382L3712S14O0 : source (382,3712,14,0) = some P382L3712S14O0.box := by decide +kernel
theorem sourceP382L3712S15O0 : source (382,3712,15,0) = some P382L3712S15O0.box := by decide +kernel
theorem sourceP382L3712S18O0 : source (382,3712,18,0) = some P382L3712S18O0.box := by decide +kernel
theorem sourceP382L3713S15O0 : source (382,3713,15,0) = some P382L3713S15O0.box := by decide +kernel
theorem sourceP382L3713S16O0 : source (382,3713,16,0) = some P382L3713S16O0.box := by decide +kernel
theorem sourceP382L3713S17O0 : source (382,3713,17,0) = some P382L3713S17O0.box := by decide +kernel
theorem sourceP382L3713S18O0 : source (382,3713,18,0) = some P382L3713S18O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (382,3711,14,0) ∨ k = (382,3711,15,0) ∨ k = (382,3711,16,0) ∨ k = (382,3711,17,0) ∨ k = (382,3712,2,0) ∨ k = (382,3712,3,0) ∨ k = (382,3712,10,0) ∨ k = (382,3712,11,0) ∨ k = (382,3712,12,0) ∨ k = (382,3712,14,0) ∨ k = (382,3712,15,0) ∨ k = (382,3712,18,0) ∨ k = (382,3713,15,0) ∨ k = (382,3713,16,0) ∨ k = (382,3713,17,0) ∨ k = (382,3713,18,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0382.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P382L3711S14O0.box = b := Option.some.inj (sourceP382L3711S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0005.rowP382L3711S14O0 p w inside
  · subst k
    have same : P382L3711S15O0.box = b := Option.some.inj (sourceP382L3711S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0005.rowP382L3711S15O0 p w inside
  · subst k
    have same : P382L3711S16O0.box = b := Option.some.inj (sourceP382L3711S16O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0005.rowP382L3711S16O0 p w inside
  · subst k
    have same : P382L3711S17O0.box = b := Option.some.inj (sourceP382L3711S17O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0005.rowP382L3711S17O0 p w inside
  · subst k
    have same : P382L3712S2O0.box = b := Option.some.inj (sourceP382L3712S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0005.rowP382L3712S2O0 p w inside
  · subst k
    have same : P382L3712S3O0.box = b := Option.some.inj (sourceP382L3712S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0005.rowP382L3712S3O0 p w inside
  · subst k
    have same : P382L3712S10O0.box = b := Option.some.inj (sourceP382L3712S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0005.rowP382L3712S10O0 p w inside
  · subst k
    have same : P382L3712S11O0.box = b := Option.some.inj (sourceP382L3712S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0005.rowP382L3712S11O0 p w inside
  · subst k
    have same : P382L3712S12O0.box = b := Option.some.inj (sourceP382L3712S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0005.rowP382L3712S12O0 p w inside
  · subst k
    have same : P382L3712S14O0.box = b := Option.some.inj (sourceP382L3712S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0005.rowP382L3712S14O0 p w inside
  · subst k
    have same : P382L3712S15O0.box = b := Option.some.inj (sourceP382L3712S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0005.rowP382L3712S15O0 p w inside
  · subst k
    have same : P382L3712S18O0.box = b := Option.some.inj (sourceP382L3712S18O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0005.rowP382L3712S18O0 p w inside
  · subst k
    have same : P382L3713S15O0.box = b := Option.some.inj (sourceP382L3713S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0005.rowP382L3713S15O0 p w inside
  · subst k
    have same : P382L3713S16O0.box = b := Option.some.inj (sourceP382L3713S16O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0005.rowP382L3713S16O0 p w inside
  · subst k
    have same : P382L3713S17O0.box = b := Option.some.inj (sourceP382L3713S17O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0005.rowP382L3713S17O0 p w inside
  · subst k
    have same : P382L3713S18O0.box = b := Option.some.inj (sourceP382L3713S18O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0005.rowP382L3713S18O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0382Block0005
