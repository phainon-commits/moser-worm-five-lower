import Cloud.Route.Crop.AppliedLinksPart0768Block0115
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0115
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,27534,17,0),P768L27534S17O0.box),((768,27534,21,0),P768L27534S21O0.box),((768,27534,22,0),P768L27534S22O0.box),((768,27534,25,0),P768L27534S25O0.box),((768,27534,26,0),P768L27534S26O0.box),((768,27534,27,0),P768L27534S27O0.box),((768,27534,28,0),P768L27534S28O0.box),((768,27534,29,0),P768L27534S29O0.box),((768,27534,30,0),P768L27534S30O0.box),((768,27534,31,0),P768L27534S31O0.box),((768,27534,32,0),P768L27534S32O0.box),((768,27534,33,0),P768L27534S33O0.box),((768,27534,34,0),P768L27534S34O0.box),((768,27536,0,0),P768L27536S0O0.box),((768,27536,1,0),P768L27536S1O0.box),((768,27536,2,0),P768L27536S2O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L27534S17O0 : source (768,27534,17,0) = some P768L27534S17O0.box := by decide +kernel
theorem sourceP768L27534S21O0 : source (768,27534,21,0) = some P768L27534S21O0.box := by decide +kernel
theorem sourceP768L27534S22O0 : source (768,27534,22,0) = some P768L27534S22O0.box := by decide +kernel
theorem sourceP768L27534S25O0 : source (768,27534,25,0) = some P768L27534S25O0.box := by decide +kernel
theorem sourceP768L27534S26O0 : source (768,27534,26,0) = some P768L27534S26O0.box := by decide +kernel
theorem sourceP768L27534S27O0 : source (768,27534,27,0) = some P768L27534S27O0.box := by decide +kernel
theorem sourceP768L27534S28O0 : source (768,27534,28,0) = some P768L27534S28O0.box := by decide +kernel
theorem sourceP768L27534S29O0 : source (768,27534,29,0) = some P768L27534S29O0.box := by decide +kernel
theorem sourceP768L27534S30O0 : source (768,27534,30,0) = some P768L27534S30O0.box := by decide +kernel
theorem sourceP768L27534S31O0 : source (768,27534,31,0) = some P768L27534S31O0.box := by decide +kernel
theorem sourceP768L27534S32O0 : source (768,27534,32,0) = some P768L27534S32O0.box := by decide +kernel
theorem sourceP768L27534S33O0 : source (768,27534,33,0) = some P768L27534S33O0.box := by decide +kernel
theorem sourceP768L27534S34O0 : source (768,27534,34,0) = some P768L27534S34O0.box := by decide +kernel
theorem sourceP768L27536S0O0 : source (768,27536,0,0) = some P768L27536S0O0.box := by decide +kernel
theorem sourceP768L27536S1O0 : source (768,27536,1,0) = some P768L27536S1O0.box := by decide +kernel
theorem sourceP768L27536S2O0 : source (768,27536,2,0) = some P768L27536S2O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,27534,17,0) ∨ k = (768,27534,21,0) ∨ k = (768,27534,22,0) ∨ k = (768,27534,25,0) ∨ k = (768,27534,26,0) ∨ k = (768,27534,27,0) ∨ k = (768,27534,28,0) ∨ k = (768,27534,29,0) ∨ k = (768,27534,30,0) ∨ k = (768,27534,31,0) ∨ k = (768,27534,32,0) ∨ k = (768,27534,33,0) ∨ k = (768,27534,34,0) ∨ k = (768,27536,0,0) ∨ k = (768,27536,1,0) ∨ k = (768,27536,2,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L27534S17O0.box = b := Option.some.inj (sourceP768L27534S17O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0115.rowP768L27534S17O0 p w inside
  · subst k
    have same : P768L27534S21O0.box = b := Option.some.inj (sourceP768L27534S21O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0115.rowP768L27534S21O0 p w inside
  · subst k
    have same : P768L27534S22O0.box = b := Option.some.inj (sourceP768L27534S22O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0115.rowP768L27534S22O0 p w inside
  · subst k
    have same : P768L27534S25O0.box = b := Option.some.inj (sourceP768L27534S25O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0115.rowP768L27534S25O0 p w inside
  · subst k
    have same : P768L27534S26O0.box = b := Option.some.inj (sourceP768L27534S26O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0115.rowP768L27534S26O0 p w inside
  · subst k
    have same : P768L27534S27O0.box = b := Option.some.inj (sourceP768L27534S27O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0115.rowP768L27534S27O0 p w inside
  · subst k
    have same : P768L27534S28O0.box = b := Option.some.inj (sourceP768L27534S28O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0115.rowP768L27534S28O0 p w inside
  · subst k
    have same : P768L27534S29O0.box = b := Option.some.inj (sourceP768L27534S29O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0115.rowP768L27534S29O0 p w inside
  · subst k
    have same : P768L27534S30O0.box = b := Option.some.inj (sourceP768L27534S30O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0115.rowP768L27534S30O0 p w inside
  · subst k
    have same : P768L27534S31O0.box = b := Option.some.inj (sourceP768L27534S31O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0115.rowP768L27534S31O0 p w inside
  · subst k
    have same : P768L27534S32O0.box = b := Option.some.inj (sourceP768L27534S32O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0115.rowP768L27534S32O0 p w inside
  · subst k
    have same : P768L27534S33O0.box = b := Option.some.inj (sourceP768L27534S33O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0115.rowP768L27534S33O0 p w inside
  · subst k
    have same : P768L27534S34O0.box = b := Option.some.inj (sourceP768L27534S34O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0115.rowP768L27534S34O0 p w inside
  · subst k
    have same : P768L27536S0O0.box = b := Option.some.inj (sourceP768L27536S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0115.rowP768L27536S0O0 p w inside
  · subst k
    have same : P768L27536S1O0.box = b := Option.some.inj (sourceP768L27536S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0115.rowP768L27536S1O0 p w inside
  · subst k
    have same : P768L27536S2O0.box = b := Option.some.inj (sourceP768L27536S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0115.rowP768L27536S2O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0115
