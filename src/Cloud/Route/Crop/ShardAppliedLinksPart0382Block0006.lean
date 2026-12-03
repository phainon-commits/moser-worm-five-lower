import Cloud.Route.Crop.AppliedLinksPart0382Block0006
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0382Block0006
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((382,3713,27,0),P382L3713S27O0.box),((382,3713,28,0),P382L3713S28O0.box),((382,3713,30,0),P382L3713S30O0.box),((382,3713,31,0),P382L3713S31O0.box),((382,3713,33,0),P382L3713S33O0.box),((382,3713,34,0),P382L3713S34O0.box),((382,3713,35,0),P382L3713S35O0.box),((382,3713,36,0),P382L3713S36O0.box),((382,3713,37,0),P382L3713S37O0.box),((382,3713,39,0),P382L3713S39O0.box),((382,3717,1,0),P382L3717S1O0.box),((382,3718,13,0),P382L3718S13O0.box),((382,3718,14,0),P382L3718S14O0.box),((382,3773,4,0),P382L3773S4O0.box),((382,3777,4,0),P382L3777S4O0.box),((382,3805,6,0),P382L3805S6O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP382L3713S27O0 : source (382,3713,27,0) = some P382L3713S27O0.box := by decide +kernel
theorem sourceP382L3713S28O0 : source (382,3713,28,0) = some P382L3713S28O0.box := by decide +kernel
theorem sourceP382L3713S30O0 : source (382,3713,30,0) = some P382L3713S30O0.box := by decide +kernel
theorem sourceP382L3713S31O0 : source (382,3713,31,0) = some P382L3713S31O0.box := by decide +kernel
theorem sourceP382L3713S33O0 : source (382,3713,33,0) = some P382L3713S33O0.box := by decide +kernel
theorem sourceP382L3713S34O0 : source (382,3713,34,0) = some P382L3713S34O0.box := by decide +kernel
theorem sourceP382L3713S35O0 : source (382,3713,35,0) = some P382L3713S35O0.box := by decide +kernel
theorem sourceP382L3713S36O0 : source (382,3713,36,0) = some P382L3713S36O0.box := by decide +kernel
theorem sourceP382L3713S37O0 : source (382,3713,37,0) = some P382L3713S37O0.box := by decide +kernel
theorem sourceP382L3713S39O0 : source (382,3713,39,0) = some P382L3713S39O0.box := by decide +kernel
theorem sourceP382L3717S1O0 : source (382,3717,1,0) = some P382L3717S1O0.box := by decide +kernel
theorem sourceP382L3718S13O0 : source (382,3718,13,0) = some P382L3718S13O0.box := by decide +kernel
theorem sourceP382L3718S14O0 : source (382,3718,14,0) = some P382L3718S14O0.box := by decide +kernel
theorem sourceP382L3773S4O0 : source (382,3773,4,0) = some P382L3773S4O0.box := by decide +kernel
theorem sourceP382L3777S4O0 : source (382,3777,4,0) = some P382L3777S4O0.box := by decide +kernel
theorem sourceP382L3805S6O0 : source (382,3805,6,0) = some P382L3805S6O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (382,3713,27,0) ∨ k = (382,3713,28,0) ∨ k = (382,3713,30,0) ∨ k = (382,3713,31,0) ∨ k = (382,3713,33,0) ∨ k = (382,3713,34,0) ∨ k = (382,3713,35,0) ∨ k = (382,3713,36,0) ∨ k = (382,3713,37,0) ∨ k = (382,3713,39,0) ∨ k = (382,3717,1,0) ∨ k = (382,3718,13,0) ∨ k = (382,3718,14,0) ∨ k = (382,3773,4,0) ∨ k = (382,3777,4,0) ∨ k = (382,3805,6,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0382.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P382L3713S27O0.box = b := Option.some.inj (sourceP382L3713S27O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0006.rowP382L3713S27O0 p w inside
  · subst k
    have same : P382L3713S28O0.box = b := Option.some.inj (sourceP382L3713S28O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0006.rowP382L3713S28O0 p w inside
  · subst k
    have same : P382L3713S30O0.box = b := Option.some.inj (sourceP382L3713S30O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0006.rowP382L3713S30O0 p w inside
  · subst k
    have same : P382L3713S31O0.box = b := Option.some.inj (sourceP382L3713S31O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0006.rowP382L3713S31O0 p w inside
  · subst k
    have same : P382L3713S33O0.box = b := Option.some.inj (sourceP382L3713S33O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0006.rowP382L3713S33O0 p w inside
  · subst k
    have same : P382L3713S34O0.box = b := Option.some.inj (sourceP382L3713S34O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0006.rowP382L3713S34O0 p w inside
  · subst k
    have same : P382L3713S35O0.box = b := Option.some.inj (sourceP382L3713S35O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0006.rowP382L3713S35O0 p w inside
  · subst k
    have same : P382L3713S36O0.box = b := Option.some.inj (sourceP382L3713S36O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0006.rowP382L3713S36O0 p w inside
  · subst k
    have same : P382L3713S37O0.box = b := Option.some.inj (sourceP382L3713S37O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0006.rowP382L3713S37O0 p w inside
  · subst k
    have same : P382L3713S39O0.box = b := Option.some.inj (sourceP382L3713S39O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0006.rowP382L3713S39O0 p w inside
  · subst k
    have same : P382L3717S1O0.box = b := Option.some.inj (sourceP382L3717S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0006.rowP382L3717S1O0 p w inside
  · subst k
    have same : P382L3718S13O0.box = b := Option.some.inj (sourceP382L3718S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0006.rowP382L3718S13O0 p w inside
  · subst k
    have same : P382L3718S14O0.box = b := Option.some.inj (sourceP382L3718S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0006.rowP382L3718S14O0 p w inside
  · subst k
    have same : P382L3773S4O0.box = b := Option.some.inj (sourceP382L3773S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0006.rowP382L3773S4O0 p w inside
  · subst k
    have same : P382L3777S4O0.box = b := Option.some.inj (sourceP382L3777S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0006.rowP382L3777S4O0 p w inside
  · subst k
    have same : P382L3805S6O0.box = b := Option.some.inj (sourceP382L3805S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0006.rowP382L3805S6O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0382Block0006
