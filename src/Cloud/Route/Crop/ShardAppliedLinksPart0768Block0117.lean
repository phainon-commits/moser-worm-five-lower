import Cloud.Route.Crop.AppliedLinksPart0768Block0117
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0117
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,27536,29,0),P768L27536S29O0.box),((768,27536,30,0),P768L27536S30O0.box),((768,27536,31,0),P768L27536S31O0.box),((768,27536,32,0),P768L27536S32O0.box),((768,27536,33,0),P768L27536S33O0.box),((768,27536,34,0),P768L27536S34O0.box),((768,27536,35,0),P768L27536S35O0.box),((768,27537,0,0),P768L27537S0O0.box),((768,27537,1,0),P768L27537S1O0.box),((768,27537,2,0),P768L27537S2O0.box),((768,27537,3,0),P768L27537S3O0.box),((768,27537,4,0),P768L27537S4O0.box),((768,27537,5,0),P768L27537S5O0.box),((768,27537,6,0),P768L27537S6O0.box),((768,27537,7,0),P768L27537S7O0.box),((768,27537,8,0),P768L27537S8O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L27536S29O0 : source (768,27536,29,0) = some P768L27536S29O0.box := by decide +kernel
theorem sourceP768L27536S30O0 : source (768,27536,30,0) = some P768L27536S30O0.box := by decide +kernel
theorem sourceP768L27536S31O0 : source (768,27536,31,0) = some P768L27536S31O0.box := by decide +kernel
theorem sourceP768L27536S32O0 : source (768,27536,32,0) = some P768L27536S32O0.box := by decide +kernel
theorem sourceP768L27536S33O0 : source (768,27536,33,0) = some P768L27536S33O0.box := by decide +kernel
theorem sourceP768L27536S34O0 : source (768,27536,34,0) = some P768L27536S34O0.box := by decide +kernel
theorem sourceP768L27536S35O0 : source (768,27536,35,0) = some P768L27536S35O0.box := by decide +kernel
theorem sourceP768L27537S0O0 : source (768,27537,0,0) = some P768L27537S0O0.box := by decide +kernel
theorem sourceP768L27537S1O0 : source (768,27537,1,0) = some P768L27537S1O0.box := by decide +kernel
theorem sourceP768L27537S2O0 : source (768,27537,2,0) = some P768L27537S2O0.box := by decide +kernel
theorem sourceP768L27537S3O0 : source (768,27537,3,0) = some P768L27537S3O0.box := by decide +kernel
theorem sourceP768L27537S4O0 : source (768,27537,4,0) = some P768L27537S4O0.box := by decide +kernel
theorem sourceP768L27537S5O0 : source (768,27537,5,0) = some P768L27537S5O0.box := by decide +kernel
theorem sourceP768L27537S6O0 : source (768,27537,6,0) = some P768L27537S6O0.box := by decide +kernel
theorem sourceP768L27537S7O0 : source (768,27537,7,0) = some P768L27537S7O0.box := by decide +kernel
theorem sourceP768L27537S8O0 : source (768,27537,8,0) = some P768L27537S8O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,27536,29,0) ∨ k = (768,27536,30,0) ∨ k = (768,27536,31,0) ∨ k = (768,27536,32,0) ∨ k = (768,27536,33,0) ∨ k = (768,27536,34,0) ∨ k = (768,27536,35,0) ∨ k = (768,27537,0,0) ∨ k = (768,27537,1,0) ∨ k = (768,27537,2,0) ∨ k = (768,27537,3,0) ∨ k = (768,27537,4,0) ∨ k = (768,27537,5,0) ∨ k = (768,27537,6,0) ∨ k = (768,27537,7,0) ∨ k = (768,27537,8,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L27536S29O0.box = b := Option.some.inj (sourceP768L27536S29O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0117.rowP768L27536S29O0 p w inside
  · subst k
    have same : P768L27536S30O0.box = b := Option.some.inj (sourceP768L27536S30O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0117.rowP768L27536S30O0 p w inside
  · subst k
    have same : P768L27536S31O0.box = b := Option.some.inj (sourceP768L27536S31O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0117.rowP768L27536S31O0 p w inside
  · subst k
    have same : P768L27536S32O0.box = b := Option.some.inj (sourceP768L27536S32O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0117.rowP768L27536S32O0 p w inside
  · subst k
    have same : P768L27536S33O0.box = b := Option.some.inj (sourceP768L27536S33O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0117.rowP768L27536S33O0 p w inside
  · subst k
    have same : P768L27536S34O0.box = b := Option.some.inj (sourceP768L27536S34O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0117.rowP768L27536S34O0 p w inside
  · subst k
    have same : P768L27536S35O0.box = b := Option.some.inj (sourceP768L27536S35O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0117.rowP768L27536S35O0 p w inside
  · subst k
    have same : P768L27537S0O0.box = b := Option.some.inj (sourceP768L27537S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0117.rowP768L27537S0O0 p w inside
  · subst k
    have same : P768L27537S1O0.box = b := Option.some.inj (sourceP768L27537S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0117.rowP768L27537S1O0 p w inside
  · subst k
    have same : P768L27537S2O0.box = b := Option.some.inj (sourceP768L27537S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0117.rowP768L27537S2O0 p w inside
  · subst k
    have same : P768L27537S3O0.box = b := Option.some.inj (sourceP768L27537S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0117.rowP768L27537S3O0 p w inside
  · subst k
    have same : P768L27537S4O0.box = b := Option.some.inj (sourceP768L27537S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0117.rowP768L27537S4O0 p w inside
  · subst k
    have same : P768L27537S5O0.box = b := Option.some.inj (sourceP768L27537S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0117.rowP768L27537S5O0 p w inside
  · subst k
    have same : P768L27537S6O0.box = b := Option.some.inj (sourceP768L27537S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0117.rowP768L27537S6O0 p w inside
  · subst k
    have same : P768L27537S7O0.box = b := Option.some.inj (sourceP768L27537S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0117.rowP768L27537S7O0 p w inside
  · subst k
    have same : P768L27537S8O0.box = b := Option.some.inj (sourceP768L27537S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0117.rowP768L27537S8O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0117
