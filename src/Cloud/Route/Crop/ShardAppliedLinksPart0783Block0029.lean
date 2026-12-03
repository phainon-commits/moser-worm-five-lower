import Cloud.Route.Crop.AppliedLinksPart0783Block0029
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0783Block0029
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((783,3067,24,0),P783L3067S24O0.box),((783,3067,25,0),P783L3067S25O0.box),((783,3067,26,0),P783L3067S26O0.box),((783,3067,27,0),P783L3067S27O0.box),((783,3067,28,0),P783L3067S28O0.box),((783,3067,30,0),P783L3067S30O0.box),((783,3067,31,0),P783L3067S31O0.box),((783,3067,32,0),P783L3067S32O0.box),((783,3067,33,0),P783L3067S33O0.box),((783,3067,34,0),P783L3067S34O0.box),((783,3067,35,0),P783L3067S35O0.box),((783,3067,36,0),P783L3067S36O0.box),((783,3067,37,0),P783L3067S37O0.box),((783,3284,0,0),P783L3284S0O0.box),((783,3284,1,0),P783L3284S1O0.box),((783,3284,2,0),P783L3284S2O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP783L3067S24O0 : source (783,3067,24,0) = some P783L3067S24O0.box := by decide +kernel
theorem sourceP783L3067S25O0 : source (783,3067,25,0) = some P783L3067S25O0.box := by decide +kernel
theorem sourceP783L3067S26O0 : source (783,3067,26,0) = some P783L3067S26O0.box := by decide +kernel
theorem sourceP783L3067S27O0 : source (783,3067,27,0) = some P783L3067S27O0.box := by decide +kernel
theorem sourceP783L3067S28O0 : source (783,3067,28,0) = some P783L3067S28O0.box := by decide +kernel
theorem sourceP783L3067S30O0 : source (783,3067,30,0) = some P783L3067S30O0.box := by decide +kernel
theorem sourceP783L3067S31O0 : source (783,3067,31,0) = some P783L3067S31O0.box := by decide +kernel
theorem sourceP783L3067S32O0 : source (783,3067,32,0) = some P783L3067S32O0.box := by decide +kernel
theorem sourceP783L3067S33O0 : source (783,3067,33,0) = some P783L3067S33O0.box := by decide +kernel
theorem sourceP783L3067S34O0 : source (783,3067,34,0) = some P783L3067S34O0.box := by decide +kernel
theorem sourceP783L3067S35O0 : source (783,3067,35,0) = some P783L3067S35O0.box := by decide +kernel
theorem sourceP783L3067S36O0 : source (783,3067,36,0) = some P783L3067S36O0.box := by decide +kernel
theorem sourceP783L3067S37O0 : source (783,3067,37,0) = some P783L3067S37O0.box := by decide +kernel
theorem sourceP783L3284S0O0 : source (783,3284,0,0) = some P783L3284S0O0.box := by decide +kernel
theorem sourceP783L3284S1O0 : source (783,3284,1,0) = some P783L3284S1O0.box := by decide +kernel
theorem sourceP783L3284S2O0 : source (783,3284,2,0) = some P783L3284S2O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (783,3067,24,0) ∨ k = (783,3067,25,0) ∨ k = (783,3067,26,0) ∨ k = (783,3067,27,0) ∨ k = (783,3067,28,0) ∨ k = (783,3067,30,0) ∨ k = (783,3067,31,0) ∨ k = (783,3067,32,0) ∨ k = (783,3067,33,0) ∨ k = (783,3067,34,0) ∨ k = (783,3067,35,0) ∨ k = (783,3067,36,0) ∨ k = (783,3067,37,0) ∨ k = (783,3284,0,0) ∨ k = (783,3284,1,0) ∨ k = (783,3284,2,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0783.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P783L3067S24O0.box = b := Option.some.inj (sourceP783L3067S24O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0029.rowP783L3067S24O0 p w inside
  · subst k
    have same : P783L3067S25O0.box = b := Option.some.inj (sourceP783L3067S25O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0029.rowP783L3067S25O0 p w inside
  · subst k
    have same : P783L3067S26O0.box = b := Option.some.inj (sourceP783L3067S26O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0029.rowP783L3067S26O0 p w inside
  · subst k
    have same : P783L3067S27O0.box = b := Option.some.inj (sourceP783L3067S27O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0029.rowP783L3067S27O0 p w inside
  · subst k
    have same : P783L3067S28O0.box = b := Option.some.inj (sourceP783L3067S28O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0029.rowP783L3067S28O0 p w inside
  · subst k
    have same : P783L3067S30O0.box = b := Option.some.inj (sourceP783L3067S30O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0029.rowP783L3067S30O0 p w inside
  · subst k
    have same : P783L3067S31O0.box = b := Option.some.inj (sourceP783L3067S31O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0029.rowP783L3067S31O0 p w inside
  · subst k
    have same : P783L3067S32O0.box = b := Option.some.inj (sourceP783L3067S32O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0029.rowP783L3067S32O0 p w inside
  · subst k
    have same : P783L3067S33O0.box = b := Option.some.inj (sourceP783L3067S33O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0029.rowP783L3067S33O0 p w inside
  · subst k
    have same : P783L3067S34O0.box = b := Option.some.inj (sourceP783L3067S34O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0029.rowP783L3067S34O0 p w inside
  · subst k
    have same : P783L3067S35O0.box = b := Option.some.inj (sourceP783L3067S35O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0029.rowP783L3067S35O0 p w inside
  · subst k
    have same : P783L3067S36O0.box = b := Option.some.inj (sourceP783L3067S36O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0029.rowP783L3067S36O0 p w inside
  · subst k
    have same : P783L3067S37O0.box = b := Option.some.inj (sourceP783L3067S37O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0029.rowP783L3067S37O0 p w inside
  · subst k
    have same : P783L3284S0O0.box = b := Option.some.inj (sourceP783L3284S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0029.rowP783L3284S0O0 p w inside
  · subst k
    have same : P783L3284S1O0.box = b := Option.some.inj (sourceP783L3284S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0029.rowP783L3284S1O0 p w inside
  · subst k
    have same : P783L3284S2O0.box = b := Option.some.inj (sourceP783L3284S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0029.rowP783L3284S2O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0783Block0029
