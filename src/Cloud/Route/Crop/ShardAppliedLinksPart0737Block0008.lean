import Cloud.Route.Crop.AppliedLinksPart0737Block0008
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0737Block0008
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((737,1033,20,0),P737L1033S20O0.box),((737,1033,22,0),P737L1033S22O0.box),((737,1033,23,0),P737L1033S23O0.box),((737,1033,24,0),P737L1033S24O0.box),((737,1033,25,0),P737L1033S25O0.box),((737,1033,28,0),P737L1033S28O0.box),((737,1033,29,0),P737L1033S29O0.box),((737,1033,30,0),P737L1033S30O0.box),((737,1033,31,0),P737L1033S31O0.box),((737,1033,32,0),P737L1033S32O0.box),((737,1033,33,0),P737L1033S33O0.box),((737,1224,0,0),P737L1224S0O0.box),((737,1224,1,0),P737L1224S1O0.box),((737,1224,2,0),P737L1224S2O0.box),((737,1237,4,0),P737L1237S4O0.box),((737,1237,5,0),P737L1237S5O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP737L1033S20O0 : source (737,1033,20,0) = some P737L1033S20O0.box := by decide +kernel
theorem sourceP737L1033S22O0 : source (737,1033,22,0) = some P737L1033S22O0.box := by decide +kernel
theorem sourceP737L1033S23O0 : source (737,1033,23,0) = some P737L1033S23O0.box := by decide +kernel
theorem sourceP737L1033S24O0 : source (737,1033,24,0) = some P737L1033S24O0.box := by decide +kernel
theorem sourceP737L1033S25O0 : source (737,1033,25,0) = some P737L1033S25O0.box := by decide +kernel
theorem sourceP737L1033S28O0 : source (737,1033,28,0) = some P737L1033S28O0.box := by decide +kernel
theorem sourceP737L1033S29O0 : source (737,1033,29,0) = some P737L1033S29O0.box := by decide +kernel
theorem sourceP737L1033S30O0 : source (737,1033,30,0) = some P737L1033S30O0.box := by decide +kernel
theorem sourceP737L1033S31O0 : source (737,1033,31,0) = some P737L1033S31O0.box := by decide +kernel
theorem sourceP737L1033S32O0 : source (737,1033,32,0) = some P737L1033S32O0.box := by decide +kernel
theorem sourceP737L1033S33O0 : source (737,1033,33,0) = some P737L1033S33O0.box := by decide +kernel
theorem sourceP737L1224S0O0 : source (737,1224,0,0) = some P737L1224S0O0.box := by decide +kernel
theorem sourceP737L1224S1O0 : source (737,1224,1,0) = some P737L1224S1O0.box := by decide +kernel
theorem sourceP737L1224S2O0 : source (737,1224,2,0) = some P737L1224S2O0.box := by decide +kernel
theorem sourceP737L1237S4O0 : source (737,1237,4,0) = some P737L1237S4O0.box := by decide +kernel
theorem sourceP737L1237S5O0 : source (737,1237,5,0) = some P737L1237S5O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (737,1033,20,0) ∨ k = (737,1033,22,0) ∨ k = (737,1033,23,0) ∨ k = (737,1033,24,0) ∨ k = (737,1033,25,0) ∨ k = (737,1033,28,0) ∨ k = (737,1033,29,0) ∨ k = (737,1033,30,0) ∨ k = (737,1033,31,0) ∨ k = (737,1033,32,0) ∨ k = (737,1033,33,0) ∨ k = (737,1224,0,0) ∨ k = (737,1224,1,0) ∨ k = (737,1224,2,0) ∨ k = (737,1237,4,0) ∨ k = (737,1237,5,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0737.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P737L1033S20O0.box = b := Option.some.inj (sourceP737L1033S20O0.symm.trans found)
    subst b
    exact AppliedLinksPart0737Block0008.rowP737L1033S20O0 p w inside
  · subst k
    have same : P737L1033S22O0.box = b := Option.some.inj (sourceP737L1033S22O0.symm.trans found)
    subst b
    exact AppliedLinksPart0737Block0008.rowP737L1033S22O0 p w inside
  · subst k
    have same : P737L1033S23O0.box = b := Option.some.inj (sourceP737L1033S23O0.symm.trans found)
    subst b
    exact AppliedLinksPart0737Block0008.rowP737L1033S23O0 p w inside
  · subst k
    have same : P737L1033S24O0.box = b := Option.some.inj (sourceP737L1033S24O0.symm.trans found)
    subst b
    exact AppliedLinksPart0737Block0008.rowP737L1033S24O0 p w inside
  · subst k
    have same : P737L1033S25O0.box = b := Option.some.inj (sourceP737L1033S25O0.symm.trans found)
    subst b
    exact AppliedLinksPart0737Block0008.rowP737L1033S25O0 p w inside
  · subst k
    have same : P737L1033S28O0.box = b := Option.some.inj (sourceP737L1033S28O0.symm.trans found)
    subst b
    exact AppliedLinksPart0737Block0008.rowP737L1033S28O0 p w inside
  · subst k
    have same : P737L1033S29O0.box = b := Option.some.inj (sourceP737L1033S29O0.symm.trans found)
    subst b
    exact AppliedLinksPart0737Block0008.rowP737L1033S29O0 p w inside
  · subst k
    have same : P737L1033S30O0.box = b := Option.some.inj (sourceP737L1033S30O0.symm.trans found)
    subst b
    exact AppliedLinksPart0737Block0008.rowP737L1033S30O0 p w inside
  · subst k
    have same : P737L1033S31O0.box = b := Option.some.inj (sourceP737L1033S31O0.symm.trans found)
    subst b
    exact AppliedLinksPart0737Block0008.rowP737L1033S31O0 p w inside
  · subst k
    have same : P737L1033S32O0.box = b := Option.some.inj (sourceP737L1033S32O0.symm.trans found)
    subst b
    exact AppliedLinksPart0737Block0008.rowP737L1033S32O0 p w inside
  · subst k
    have same : P737L1033S33O0.box = b := Option.some.inj (sourceP737L1033S33O0.symm.trans found)
    subst b
    exact AppliedLinksPart0737Block0008.rowP737L1033S33O0 p w inside
  · subst k
    have same : P737L1224S0O0.box = b := Option.some.inj (sourceP737L1224S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0737Block0008.rowP737L1224S0O0 p w inside
  · subst k
    have same : P737L1224S1O0.box = b := Option.some.inj (sourceP737L1224S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0737Block0008.rowP737L1224S1O0 p w inside
  · subst k
    have same : P737L1224S2O0.box = b := Option.some.inj (sourceP737L1224S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0737Block0008.rowP737L1224S2O0 p w inside
  · subst k
    have same : P737L1237S4O0.box = b := Option.some.inj (sourceP737L1237S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0737Block0008.rowP737L1237S4O0 p w inside
  · subst k
    have same : P737L1237S5O0.box = b := Option.some.inj (sourceP737L1237S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0737Block0008.rowP737L1237S5O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0737Block0008
