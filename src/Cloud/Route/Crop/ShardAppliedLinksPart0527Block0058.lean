import Cloud.Route.Crop.AppliedLinksPart0527Block0058
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0527Block0058
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((527,5013,27,0),P527L5013S27O0.box),((527,5013,28,0),P527L5013S28O0.box),((527,5013,31,0),P527L5013S31O0.box),((527,5013,33,0),P527L5013S33O0.box),((527,5013,34,0),P527L5013S34O0.box),((527,5013,35,0),P527L5013S35O0.box),((527,5037,0,0),P527L5037S0O0.box),((527,5037,1,0),P527L5037S1O0.box),((527,5037,2,0),P527L5037S2O0.box),((527,5037,3,0),P527L5037S3O0.box),((527,5037,4,0),P527L5037S4O0.box),((527,5037,5,0),P527L5037S5O0.box),((527,5037,6,0),P527L5037S6O0.box),((527,5037,7,0),P527L5037S7O0.box),((527,5037,8,0),P527L5037S8O0.box),((527,5037,9,0),P527L5037S9O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP527L5013S27O0 : source (527,5013,27,0) = some P527L5013S27O0.box := by decide +kernel
theorem sourceP527L5013S28O0 : source (527,5013,28,0) = some P527L5013S28O0.box := by decide +kernel
theorem sourceP527L5013S31O0 : source (527,5013,31,0) = some P527L5013S31O0.box := by decide +kernel
theorem sourceP527L5013S33O0 : source (527,5013,33,0) = some P527L5013S33O0.box := by decide +kernel
theorem sourceP527L5013S34O0 : source (527,5013,34,0) = some P527L5013S34O0.box := by decide +kernel
theorem sourceP527L5013S35O0 : source (527,5013,35,0) = some P527L5013S35O0.box := by decide +kernel
theorem sourceP527L5037S0O0 : source (527,5037,0,0) = some P527L5037S0O0.box := by decide +kernel
theorem sourceP527L5037S1O0 : source (527,5037,1,0) = some P527L5037S1O0.box := by decide +kernel
theorem sourceP527L5037S2O0 : source (527,5037,2,0) = some P527L5037S2O0.box := by decide +kernel
theorem sourceP527L5037S3O0 : source (527,5037,3,0) = some P527L5037S3O0.box := by decide +kernel
theorem sourceP527L5037S4O0 : source (527,5037,4,0) = some P527L5037S4O0.box := by decide +kernel
theorem sourceP527L5037S5O0 : source (527,5037,5,0) = some P527L5037S5O0.box := by decide +kernel
theorem sourceP527L5037S6O0 : source (527,5037,6,0) = some P527L5037S6O0.box := by decide +kernel
theorem sourceP527L5037S7O0 : source (527,5037,7,0) = some P527L5037S7O0.box := by decide +kernel
theorem sourceP527L5037S8O0 : source (527,5037,8,0) = some P527L5037S8O0.box := by decide +kernel
theorem sourceP527L5037S9O0 : source (527,5037,9,0) = some P527L5037S9O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (527,5013,27,0) ∨ k = (527,5013,28,0) ∨ k = (527,5013,31,0) ∨ k = (527,5013,33,0) ∨ k = (527,5013,34,0) ∨ k = (527,5013,35,0) ∨ k = (527,5037,0,0) ∨ k = (527,5037,1,0) ∨ k = (527,5037,2,0) ∨ k = (527,5037,3,0) ∨ k = (527,5037,4,0) ∨ k = (527,5037,5,0) ∨ k = (527,5037,6,0) ∨ k = (527,5037,7,0) ∨ k = (527,5037,8,0) ∨ k = (527,5037,9,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0527.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P527L5013S27O0.box = b := Option.some.inj (sourceP527L5013S27O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0058.rowP527L5013S27O0 p w inside
  · subst k
    have same : P527L5013S28O0.box = b := Option.some.inj (sourceP527L5013S28O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0058.rowP527L5013S28O0 p w inside
  · subst k
    have same : P527L5013S31O0.box = b := Option.some.inj (sourceP527L5013S31O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0058.rowP527L5013S31O0 p w inside
  · subst k
    have same : P527L5013S33O0.box = b := Option.some.inj (sourceP527L5013S33O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0058.rowP527L5013S33O0 p w inside
  · subst k
    have same : P527L5013S34O0.box = b := Option.some.inj (sourceP527L5013S34O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0058.rowP527L5013S34O0 p w inside
  · subst k
    have same : P527L5013S35O0.box = b := Option.some.inj (sourceP527L5013S35O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0058.rowP527L5013S35O0 p w inside
  · subst k
    have same : P527L5037S0O0.box = b := Option.some.inj (sourceP527L5037S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0058.rowP527L5037S0O0 p w inside
  · subst k
    have same : P527L5037S1O0.box = b := Option.some.inj (sourceP527L5037S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0058.rowP527L5037S1O0 p w inside
  · subst k
    have same : P527L5037S2O0.box = b := Option.some.inj (sourceP527L5037S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0058.rowP527L5037S2O0 p w inside
  · subst k
    have same : P527L5037S3O0.box = b := Option.some.inj (sourceP527L5037S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0058.rowP527L5037S3O0 p w inside
  · subst k
    have same : P527L5037S4O0.box = b := Option.some.inj (sourceP527L5037S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0058.rowP527L5037S4O0 p w inside
  · subst k
    have same : P527L5037S5O0.box = b := Option.some.inj (sourceP527L5037S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0058.rowP527L5037S5O0 p w inside
  · subst k
    have same : P527L5037S6O0.box = b := Option.some.inj (sourceP527L5037S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0058.rowP527L5037S6O0 p w inside
  · subst k
    have same : P527L5037S7O0.box = b := Option.some.inj (sourceP527L5037S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0058.rowP527L5037S7O0 p w inside
  · subst k
    have same : P527L5037S8O0.box = b := Option.some.inj (sourceP527L5037S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0058.rowP527L5037S8O0 p w inside
  · subst k
    have same : P527L5037S9O0.box = b := Option.some.inj (sourceP527L5037S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0058.rowP527L5037S9O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0527Block0058
