import Cloud.Route.Crop.AppliedLinksPart0382Block0007
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0382Block0007
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((382,3831,1,0),P382L3831S1O0.box),((382,3831,2,0),P382L3831S2O0.box),((382,3831,4,0),P382L3831S4O0.box),((382,3836,7,0),P382L3836S7O0.box),((382,3836,17,0),P382L3836S17O0.box),((382,3836,28,0),P382L3836S28O0.box),((382,3836,34,0),P382L3836S34O0.box),((382,4358,1,0),P382L4358S1O0.box),((382,4358,2,0),P382L4358S2O0.box),((382,4358,3,0),P382L4358S3O0.box),((382,4358,4,0),P382L4358S4O0.box),((382,4358,5,0),P382L4358S5O0.box),((382,4358,6,0),P382L4358S6O0.box),((382,4358,7,0),P382L4358S7O0.box),((382,4358,8,0),P382L4358S8O0.box),((382,4412,1,0),P382L4412S1O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP382L3831S1O0 : source (382,3831,1,0) = some P382L3831S1O0.box := by decide +kernel
theorem sourceP382L3831S2O0 : source (382,3831,2,0) = some P382L3831S2O0.box := by decide +kernel
theorem sourceP382L3831S4O0 : source (382,3831,4,0) = some P382L3831S4O0.box := by decide +kernel
theorem sourceP382L3836S7O0 : source (382,3836,7,0) = some P382L3836S7O0.box := by decide +kernel
theorem sourceP382L3836S17O0 : source (382,3836,17,0) = some P382L3836S17O0.box := by decide +kernel
theorem sourceP382L3836S28O0 : source (382,3836,28,0) = some P382L3836S28O0.box := by decide +kernel
theorem sourceP382L3836S34O0 : source (382,3836,34,0) = some P382L3836S34O0.box := by decide +kernel
theorem sourceP382L4358S1O0 : source (382,4358,1,0) = some P382L4358S1O0.box := by decide +kernel
theorem sourceP382L4358S2O0 : source (382,4358,2,0) = some P382L4358S2O0.box := by decide +kernel
theorem sourceP382L4358S3O0 : source (382,4358,3,0) = some P382L4358S3O0.box := by decide +kernel
theorem sourceP382L4358S4O0 : source (382,4358,4,0) = some P382L4358S4O0.box := by decide +kernel
theorem sourceP382L4358S5O0 : source (382,4358,5,0) = some P382L4358S5O0.box := by decide +kernel
theorem sourceP382L4358S6O0 : source (382,4358,6,0) = some P382L4358S6O0.box := by decide +kernel
theorem sourceP382L4358S7O0 : source (382,4358,7,0) = some P382L4358S7O0.box := by decide +kernel
theorem sourceP382L4358S8O0 : source (382,4358,8,0) = some P382L4358S8O0.box := by decide +kernel
theorem sourceP382L4412S1O0 : source (382,4412,1,0) = some P382L4412S1O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (382,3831,1,0) ∨ k = (382,3831,2,0) ∨ k = (382,3831,4,0) ∨ k = (382,3836,7,0) ∨ k = (382,3836,17,0) ∨ k = (382,3836,28,0) ∨ k = (382,3836,34,0) ∨ k = (382,4358,1,0) ∨ k = (382,4358,2,0) ∨ k = (382,4358,3,0) ∨ k = (382,4358,4,0) ∨ k = (382,4358,5,0) ∨ k = (382,4358,6,0) ∨ k = (382,4358,7,0) ∨ k = (382,4358,8,0) ∨ k = (382,4412,1,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0382.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P382L3831S1O0.box = b := Option.some.inj (sourceP382L3831S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0007.rowP382L3831S1O0 p w inside
  · subst k
    have same : P382L3831S2O0.box = b := Option.some.inj (sourceP382L3831S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0007.rowP382L3831S2O0 p w inside
  · subst k
    have same : P382L3831S4O0.box = b := Option.some.inj (sourceP382L3831S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0007.rowP382L3831S4O0 p w inside
  · subst k
    have same : P382L3836S7O0.box = b := Option.some.inj (sourceP382L3836S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0007.rowP382L3836S7O0 p w inside
  · subst k
    have same : P382L3836S17O0.box = b := Option.some.inj (sourceP382L3836S17O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0007.rowP382L3836S17O0 p w inside
  · subst k
    have same : P382L3836S28O0.box = b := Option.some.inj (sourceP382L3836S28O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0007.rowP382L3836S28O0 p w inside
  · subst k
    have same : P382L3836S34O0.box = b := Option.some.inj (sourceP382L3836S34O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0007.rowP382L3836S34O0 p w inside
  · subst k
    have same : P382L4358S1O0.box = b := Option.some.inj (sourceP382L4358S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0007.rowP382L4358S1O0 p w inside
  · subst k
    have same : P382L4358S2O0.box = b := Option.some.inj (sourceP382L4358S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0007.rowP382L4358S2O0 p w inside
  · subst k
    have same : P382L4358S3O0.box = b := Option.some.inj (sourceP382L4358S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0007.rowP382L4358S3O0 p w inside
  · subst k
    have same : P382L4358S4O0.box = b := Option.some.inj (sourceP382L4358S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0007.rowP382L4358S4O0 p w inside
  · subst k
    have same : P382L4358S5O0.box = b := Option.some.inj (sourceP382L4358S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0007.rowP382L4358S5O0 p w inside
  · subst k
    have same : P382L4358S6O0.box = b := Option.some.inj (sourceP382L4358S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0007.rowP382L4358S6O0 p w inside
  · subst k
    have same : P382L4358S7O0.box = b := Option.some.inj (sourceP382L4358S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0007.rowP382L4358S7O0 p w inside
  · subst k
    have same : P382L4358S8O0.box = b := Option.some.inj (sourceP382L4358S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0007.rowP382L4358S8O0 p w inside
  · subst k
    have same : P382L4412S1O0.box = b := Option.some.inj (sourceP382L4412S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0007.rowP382L4412S1O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0382Block0007
