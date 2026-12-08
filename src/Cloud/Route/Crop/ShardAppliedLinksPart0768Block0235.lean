import Cloud.Route.Crop.AppliedLinksPart0768Block0235
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0235
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,30595,8,0),P768L30595S8O0.box),((768,30595,9,0),P768L30595S9O0.box),((768,30595,19,0),P768L30595S19O0.box),((768,30595,20,0),P768L30595S20O0.box),((768,30595,21,0),P768L30595S21O0.box),((768,30595,22,0),P768L30595S22O0.box),((768,30595,27,0),P768L30595S27O0.box),((768,30595,28,0),P768L30595S28O0.box),((768,30595,33,0),P768L30595S33O0.box),((768,30595,34,0),P768L30595S34O0.box),((768,30595,35,0),P768L30595S35O0.box),((768,30595,36,0),P768L30595S36O0.box),((768,30597,0,0),P768L30597S0O0.box),((768,30597,1,0),P768L30597S1O0.box),((768,30600,6,0),P768L30600S6O0.box),((768,30600,8,0),P768L30600S8O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L30595S8O0 : source (768,30595,8,0) = some P768L30595S8O0.box := by decide +kernel
theorem sourceP768L30595S9O0 : source (768,30595,9,0) = some P768L30595S9O0.box := by decide +kernel
theorem sourceP768L30595S19O0 : source (768,30595,19,0) = some P768L30595S19O0.box := by decide +kernel
theorem sourceP768L30595S20O0 : source (768,30595,20,0) = some P768L30595S20O0.box := by decide +kernel
theorem sourceP768L30595S21O0 : source (768,30595,21,0) = some P768L30595S21O0.box := by decide +kernel
theorem sourceP768L30595S22O0 : source (768,30595,22,0) = some P768L30595S22O0.box := by decide +kernel
theorem sourceP768L30595S27O0 : source (768,30595,27,0) = some P768L30595S27O0.box := by decide +kernel
theorem sourceP768L30595S28O0 : source (768,30595,28,0) = some P768L30595S28O0.box := by decide +kernel
theorem sourceP768L30595S33O0 : source (768,30595,33,0) = some P768L30595S33O0.box := by decide +kernel
theorem sourceP768L30595S34O0 : source (768,30595,34,0) = some P768L30595S34O0.box := by decide +kernel
theorem sourceP768L30595S35O0 : source (768,30595,35,0) = some P768L30595S35O0.box := by decide +kernel
theorem sourceP768L30595S36O0 : source (768,30595,36,0) = some P768L30595S36O0.box := by decide +kernel
theorem sourceP768L30597S0O0 : source (768,30597,0,0) = some P768L30597S0O0.box := by decide +kernel
theorem sourceP768L30597S1O0 : source (768,30597,1,0) = some P768L30597S1O0.box := by decide +kernel
theorem sourceP768L30600S6O0 : source (768,30600,6,0) = some P768L30600S6O0.box := by decide +kernel
theorem sourceP768L30600S8O0 : source (768,30600,8,0) = some P768L30600S8O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,30595,8,0) ∨ k = (768,30595,9,0) ∨ k = (768,30595,19,0) ∨ k = (768,30595,20,0) ∨ k = (768,30595,21,0) ∨ k = (768,30595,22,0) ∨ k = (768,30595,27,0) ∨ k = (768,30595,28,0) ∨ k = (768,30595,33,0) ∨ k = (768,30595,34,0) ∨ k = (768,30595,35,0) ∨ k = (768,30595,36,0) ∨ k = (768,30597,0,0) ∨ k = (768,30597,1,0) ∨ k = (768,30600,6,0) ∨ k = (768,30600,8,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L30595S8O0.box = b := Option.some.inj (sourceP768L30595S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0235.rowP768L30595S8O0 p w inside
  · subst k
    have same : P768L30595S9O0.box = b := Option.some.inj (sourceP768L30595S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0235.rowP768L30595S9O0 p w inside
  · subst k
    have same : P768L30595S19O0.box = b := Option.some.inj (sourceP768L30595S19O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0235.rowP768L30595S19O0 p w inside
  · subst k
    have same : P768L30595S20O0.box = b := Option.some.inj (sourceP768L30595S20O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0235.rowP768L30595S20O0 p w inside
  · subst k
    have same : P768L30595S21O0.box = b := Option.some.inj (sourceP768L30595S21O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0235.rowP768L30595S21O0 p w inside
  · subst k
    have same : P768L30595S22O0.box = b := Option.some.inj (sourceP768L30595S22O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0235.rowP768L30595S22O0 p w inside
  · subst k
    have same : P768L30595S27O0.box = b := Option.some.inj (sourceP768L30595S27O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0235.rowP768L30595S27O0 p w inside
  · subst k
    have same : P768L30595S28O0.box = b := Option.some.inj (sourceP768L30595S28O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0235.rowP768L30595S28O0 p w inside
  · subst k
    have same : P768L30595S33O0.box = b := Option.some.inj (sourceP768L30595S33O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0235.rowP768L30595S33O0 p w inside
  · subst k
    have same : P768L30595S34O0.box = b := Option.some.inj (sourceP768L30595S34O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0235.rowP768L30595S34O0 p w inside
  · subst k
    have same : P768L30595S35O0.box = b := Option.some.inj (sourceP768L30595S35O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0235.rowP768L30595S35O0 p w inside
  · subst k
    have same : P768L30595S36O0.box = b := Option.some.inj (sourceP768L30595S36O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0235.rowP768L30595S36O0 p w inside
  · subst k
    have same : P768L30597S0O0.box = b := Option.some.inj (sourceP768L30597S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0235.rowP768L30597S0O0 p w inside
  · subst k
    have same : P768L30597S1O0.box = b := Option.some.inj (sourceP768L30597S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0235.rowP768L30597S1O0 p w inside
  · subst k
    have same : P768L30600S6O0.box = b := Option.some.inj (sourceP768L30600S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0235.rowP768L30600S6O0 p w inside
  · subst k
    have same : P768L30600S8O0.box = b := Option.some.inj (sourceP768L30600S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0235.rowP768L30600S8O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0235
