import Cloud.Route.Crop.AppliedLinksPart0737Block0006
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0737Block0006
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((737,1032,22,0),P737L1032S22O0.box),((737,1032,23,0),P737L1032S23O0.box),((737,1032,24,0),P737L1032S24O0.box),((737,1032,25,0),P737L1032S25O0.box),((737,1032,26,0),P737L1032S26O0.box),((737,1032,27,0),P737L1032S27O0.box),((737,1032,28,0),P737L1032S28O0.box),((737,1032,29,0),P737L1032S29O0.box),((737,1032,30,0),P737L1032S30O0.box),((737,1032,31,0),P737L1032S31O0.box),((737,1032,32,0),P737L1032S32O0.box),((737,1032,33,0),P737L1032S33O0.box),((737,1032,34,0),P737L1032S34O0.box),((737,1032,35,0),P737L1032S35O0.box),((737,1032,36,0),P737L1032S36O0.box),((737,1033,0,0),P737L1033S0O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP737L1032S22O0 : source (737,1032,22,0) = some P737L1032S22O0.box := by decide +kernel
theorem sourceP737L1032S23O0 : source (737,1032,23,0) = some P737L1032S23O0.box := by decide +kernel
theorem sourceP737L1032S24O0 : source (737,1032,24,0) = some P737L1032S24O0.box := by decide +kernel
theorem sourceP737L1032S25O0 : source (737,1032,25,0) = some P737L1032S25O0.box := by decide +kernel
theorem sourceP737L1032S26O0 : source (737,1032,26,0) = some P737L1032S26O0.box := by decide +kernel
theorem sourceP737L1032S27O0 : source (737,1032,27,0) = some P737L1032S27O0.box := by decide +kernel
theorem sourceP737L1032S28O0 : source (737,1032,28,0) = some P737L1032S28O0.box := by decide +kernel
theorem sourceP737L1032S29O0 : source (737,1032,29,0) = some P737L1032S29O0.box := by decide +kernel
theorem sourceP737L1032S30O0 : source (737,1032,30,0) = some P737L1032S30O0.box := by decide +kernel
theorem sourceP737L1032S31O0 : source (737,1032,31,0) = some P737L1032S31O0.box := by decide +kernel
theorem sourceP737L1032S32O0 : source (737,1032,32,0) = some P737L1032S32O0.box := by decide +kernel
theorem sourceP737L1032S33O0 : source (737,1032,33,0) = some P737L1032S33O0.box := by decide +kernel
theorem sourceP737L1032S34O0 : source (737,1032,34,0) = some P737L1032S34O0.box := by decide +kernel
theorem sourceP737L1032S35O0 : source (737,1032,35,0) = some P737L1032S35O0.box := by decide +kernel
theorem sourceP737L1032S36O0 : source (737,1032,36,0) = some P737L1032S36O0.box := by decide +kernel
theorem sourceP737L1033S0O0 : source (737,1033,0,0) = some P737L1033S0O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (737,1032,22,0) ∨ k = (737,1032,23,0) ∨ k = (737,1032,24,0) ∨ k = (737,1032,25,0) ∨ k = (737,1032,26,0) ∨ k = (737,1032,27,0) ∨ k = (737,1032,28,0) ∨ k = (737,1032,29,0) ∨ k = (737,1032,30,0) ∨ k = (737,1032,31,0) ∨ k = (737,1032,32,0) ∨ k = (737,1032,33,0) ∨ k = (737,1032,34,0) ∨ k = (737,1032,35,0) ∨ k = (737,1032,36,0) ∨ k = (737,1033,0,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0737.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P737L1032S22O0.box = b := Option.some.inj (sourceP737L1032S22O0.symm.trans found)
    subst b
    exact AppliedLinksPart0737Block0006.rowP737L1032S22O0 p w inside
  · subst k
    have same : P737L1032S23O0.box = b := Option.some.inj (sourceP737L1032S23O0.symm.trans found)
    subst b
    exact AppliedLinksPart0737Block0006.rowP737L1032S23O0 p w inside
  · subst k
    have same : P737L1032S24O0.box = b := Option.some.inj (sourceP737L1032S24O0.symm.trans found)
    subst b
    exact AppliedLinksPart0737Block0006.rowP737L1032S24O0 p w inside
  · subst k
    have same : P737L1032S25O0.box = b := Option.some.inj (sourceP737L1032S25O0.symm.trans found)
    subst b
    exact AppliedLinksPart0737Block0006.rowP737L1032S25O0 p w inside
  · subst k
    have same : P737L1032S26O0.box = b := Option.some.inj (sourceP737L1032S26O0.symm.trans found)
    subst b
    exact AppliedLinksPart0737Block0006.rowP737L1032S26O0 p w inside
  · subst k
    have same : P737L1032S27O0.box = b := Option.some.inj (sourceP737L1032S27O0.symm.trans found)
    subst b
    exact AppliedLinksPart0737Block0006.rowP737L1032S27O0 p w inside
  · subst k
    have same : P737L1032S28O0.box = b := Option.some.inj (sourceP737L1032S28O0.symm.trans found)
    subst b
    exact AppliedLinksPart0737Block0006.rowP737L1032S28O0 p w inside
  · subst k
    have same : P737L1032S29O0.box = b := Option.some.inj (sourceP737L1032S29O0.symm.trans found)
    subst b
    exact AppliedLinksPart0737Block0006.rowP737L1032S29O0 p w inside
  · subst k
    have same : P737L1032S30O0.box = b := Option.some.inj (sourceP737L1032S30O0.symm.trans found)
    subst b
    exact AppliedLinksPart0737Block0006.rowP737L1032S30O0 p w inside
  · subst k
    have same : P737L1032S31O0.box = b := Option.some.inj (sourceP737L1032S31O0.symm.trans found)
    subst b
    exact AppliedLinksPart0737Block0006.rowP737L1032S31O0 p w inside
  · subst k
    have same : P737L1032S32O0.box = b := Option.some.inj (sourceP737L1032S32O0.symm.trans found)
    subst b
    exact AppliedLinksPart0737Block0006.rowP737L1032S32O0 p w inside
  · subst k
    have same : P737L1032S33O0.box = b := Option.some.inj (sourceP737L1032S33O0.symm.trans found)
    subst b
    exact AppliedLinksPart0737Block0006.rowP737L1032S33O0 p w inside
  · subst k
    have same : P737L1032S34O0.box = b := Option.some.inj (sourceP737L1032S34O0.symm.trans found)
    subst b
    exact AppliedLinksPart0737Block0006.rowP737L1032S34O0 p w inside
  · subst k
    have same : P737L1032S35O0.box = b := Option.some.inj (sourceP737L1032S35O0.symm.trans found)
    subst b
    exact AppliedLinksPart0737Block0006.rowP737L1032S35O0 p w inside
  · subst k
    have same : P737L1032S36O0.box = b := Option.some.inj (sourceP737L1032S36O0.symm.trans found)
    subst b
    exact AppliedLinksPart0737Block0006.rowP737L1032S36O0 p w inside
  · subst k
    have same : P737L1033S0O0.box = b := Option.some.inj (sourceP737L1033S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0737Block0006.rowP737L1033S0O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0737Block0006
