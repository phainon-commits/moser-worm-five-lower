import Cloud.Route.Crop.AppliedLinksPart0768Block0152
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0152
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,27690,14,0),P768L27690S14O0.box),((768,27690,17,0),P768L27690S17O0.box),((768,27690,18,0),P768L27690S18O0.box),((768,27690,19,0),P768L27690S19O0.box),((768,27690,20,0),P768L27690S20O0.box),((768,27690,25,0),P768L27690S25O0.box),((768,27690,26,0),P768L27690S26O0.box),((768,27690,27,0),P768L27690S27O0.box),((768,27690,32,0),P768L27690S32O0.box),((768,27690,33,0),P768L27690S33O0.box),((768,27690,34,0),P768L27690S34O0.box),((768,27694,1,0),P768L27694S1O0.box),((768,27697,0,0),P768L27697S0O0.box),((768,27697,4,0),P768L27697S4O0.box),((768,27697,5,0),P768L27697S5O0.box),((768,27697,6,0),P768L27697S6O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L27690S14O0 : source (768,27690,14,0) = some P768L27690S14O0.box := by decide +kernel
theorem sourceP768L27690S17O0 : source (768,27690,17,0) = some P768L27690S17O0.box := by decide +kernel
theorem sourceP768L27690S18O0 : source (768,27690,18,0) = some P768L27690S18O0.box := by decide +kernel
theorem sourceP768L27690S19O0 : source (768,27690,19,0) = some P768L27690S19O0.box := by decide +kernel
theorem sourceP768L27690S20O0 : source (768,27690,20,0) = some P768L27690S20O0.box := by decide +kernel
theorem sourceP768L27690S25O0 : source (768,27690,25,0) = some P768L27690S25O0.box := by decide +kernel
theorem sourceP768L27690S26O0 : source (768,27690,26,0) = some P768L27690S26O0.box := by decide +kernel
theorem sourceP768L27690S27O0 : source (768,27690,27,0) = some P768L27690S27O0.box := by decide +kernel
theorem sourceP768L27690S32O0 : source (768,27690,32,0) = some P768L27690S32O0.box := by decide +kernel
theorem sourceP768L27690S33O0 : source (768,27690,33,0) = some P768L27690S33O0.box := by decide +kernel
theorem sourceP768L27690S34O0 : source (768,27690,34,0) = some P768L27690S34O0.box := by decide +kernel
theorem sourceP768L27694S1O0 : source (768,27694,1,0) = some P768L27694S1O0.box := by decide +kernel
theorem sourceP768L27697S0O0 : source (768,27697,0,0) = some P768L27697S0O0.box := by decide +kernel
theorem sourceP768L27697S4O0 : source (768,27697,4,0) = some P768L27697S4O0.box := by decide +kernel
theorem sourceP768L27697S5O0 : source (768,27697,5,0) = some P768L27697S5O0.box := by decide +kernel
theorem sourceP768L27697S6O0 : source (768,27697,6,0) = some P768L27697S6O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,27690,14,0) ∨ k = (768,27690,17,0) ∨ k = (768,27690,18,0) ∨ k = (768,27690,19,0) ∨ k = (768,27690,20,0) ∨ k = (768,27690,25,0) ∨ k = (768,27690,26,0) ∨ k = (768,27690,27,0) ∨ k = (768,27690,32,0) ∨ k = (768,27690,33,0) ∨ k = (768,27690,34,0) ∨ k = (768,27694,1,0) ∨ k = (768,27697,0,0) ∨ k = (768,27697,4,0) ∨ k = (768,27697,5,0) ∨ k = (768,27697,6,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L27690S14O0.box = b := Option.some.inj (sourceP768L27690S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0152.rowP768L27690S14O0 p w inside
  · subst k
    have same : P768L27690S17O0.box = b := Option.some.inj (sourceP768L27690S17O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0152.rowP768L27690S17O0 p w inside
  · subst k
    have same : P768L27690S18O0.box = b := Option.some.inj (sourceP768L27690S18O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0152.rowP768L27690S18O0 p w inside
  · subst k
    have same : P768L27690S19O0.box = b := Option.some.inj (sourceP768L27690S19O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0152.rowP768L27690S19O0 p w inside
  · subst k
    have same : P768L27690S20O0.box = b := Option.some.inj (sourceP768L27690S20O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0152.rowP768L27690S20O0 p w inside
  · subst k
    have same : P768L27690S25O0.box = b := Option.some.inj (sourceP768L27690S25O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0152.rowP768L27690S25O0 p w inside
  · subst k
    have same : P768L27690S26O0.box = b := Option.some.inj (sourceP768L27690S26O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0152.rowP768L27690S26O0 p w inside
  · subst k
    have same : P768L27690S27O0.box = b := Option.some.inj (sourceP768L27690S27O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0152.rowP768L27690S27O0 p w inside
  · subst k
    have same : P768L27690S32O0.box = b := Option.some.inj (sourceP768L27690S32O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0152.rowP768L27690S32O0 p w inside
  · subst k
    have same : P768L27690S33O0.box = b := Option.some.inj (sourceP768L27690S33O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0152.rowP768L27690S33O0 p w inside
  · subst k
    have same : P768L27690S34O0.box = b := Option.some.inj (sourceP768L27690S34O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0152.rowP768L27690S34O0 p w inside
  · subst k
    have same : P768L27694S1O0.box = b := Option.some.inj (sourceP768L27694S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0152.rowP768L27694S1O0 p w inside
  · subst k
    have same : P768L27697S0O0.box = b := Option.some.inj (sourceP768L27697S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0152.rowP768L27697S0O0 p w inside
  · subst k
    have same : P768L27697S4O0.box = b := Option.some.inj (sourceP768L27697S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0152.rowP768L27697S4O0 p w inside
  · subst k
    have same : P768L27697S5O0.box = b := Option.some.inj (sourceP768L27697S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0152.rowP768L27697S5O0 p w inside
  · subst k
    have same : P768L27697S6O0.box = b := Option.some.inj (sourceP768L27697S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0152.rowP768L27697S6O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0152
