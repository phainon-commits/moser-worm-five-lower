import Cloud.Route.Crop.AppliedLinksPart0270Block0059
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0270Block0059
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((270,17854,24,0),P270L17854S24O0.box),((270,17854,25,0),P270L17854S25O0.box),((270,17854,26,0),P270L17854S26O0.box),((270,17854,27,0),P270L17854S27O0.box),((270,17854,28,0),P270L17854S28O0.box),((270,17854,29,0),P270L17854S29O0.box),((270,17854,30,0),P270L17854S30O0.box),((270,17854,31,0),P270L17854S31O0.box),((270,17854,32,0),P270L17854S32O0.box),((270,17854,33,0),P270L17854S33O0.box),((270,17854,34,0),P270L17854S34O0.box),((270,17854,35,0),P270L17854S35O0.box),((270,17854,36,0),P270L17854S36O0.box),((270,17854,37,0),P270L17854S37O0.box),((270,17854,38,0),P270L17854S38O0.box),((270,17854,39,0),P270L17854S39O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP270L17854S24O0 : source (270,17854,24,0) = some P270L17854S24O0.box := by decide +kernel
theorem sourceP270L17854S25O0 : source (270,17854,25,0) = some P270L17854S25O0.box := by decide +kernel
theorem sourceP270L17854S26O0 : source (270,17854,26,0) = some P270L17854S26O0.box := by decide +kernel
theorem sourceP270L17854S27O0 : source (270,17854,27,0) = some P270L17854S27O0.box := by decide +kernel
theorem sourceP270L17854S28O0 : source (270,17854,28,0) = some P270L17854S28O0.box := by decide +kernel
theorem sourceP270L17854S29O0 : source (270,17854,29,0) = some P270L17854S29O0.box := by decide +kernel
theorem sourceP270L17854S30O0 : source (270,17854,30,0) = some P270L17854S30O0.box := by decide +kernel
theorem sourceP270L17854S31O0 : source (270,17854,31,0) = some P270L17854S31O0.box := by decide +kernel
theorem sourceP270L17854S32O0 : source (270,17854,32,0) = some P270L17854S32O0.box := by decide +kernel
theorem sourceP270L17854S33O0 : source (270,17854,33,0) = some P270L17854S33O0.box := by decide +kernel
theorem sourceP270L17854S34O0 : source (270,17854,34,0) = some P270L17854S34O0.box := by decide +kernel
theorem sourceP270L17854S35O0 : source (270,17854,35,0) = some P270L17854S35O0.box := by decide +kernel
theorem sourceP270L17854S36O0 : source (270,17854,36,0) = some P270L17854S36O0.box := by decide +kernel
theorem sourceP270L17854S37O0 : source (270,17854,37,0) = some P270L17854S37O0.box := by decide +kernel
theorem sourceP270L17854S38O0 : source (270,17854,38,0) = some P270L17854S38O0.box := by decide +kernel
theorem sourceP270L17854S39O0 : source (270,17854,39,0) = some P270L17854S39O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (270,17854,24,0) ∨ k = (270,17854,25,0) ∨ k = (270,17854,26,0) ∨ k = (270,17854,27,0) ∨ k = (270,17854,28,0) ∨ k = (270,17854,29,0) ∨ k = (270,17854,30,0) ∨ k = (270,17854,31,0) ∨ k = (270,17854,32,0) ∨ k = (270,17854,33,0) ∨ k = (270,17854,34,0) ∨ k = (270,17854,35,0) ∨ k = (270,17854,36,0) ∨ k = (270,17854,37,0) ∨ k = (270,17854,38,0) ∨ k = (270,17854,39,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0270.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P270L17854S24O0.box = b := Option.some.inj (sourceP270L17854S24O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0059.rowP270L17854S24O0 p w inside
  · subst k
    have same : P270L17854S25O0.box = b := Option.some.inj (sourceP270L17854S25O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0059.rowP270L17854S25O0 p w inside
  · subst k
    have same : P270L17854S26O0.box = b := Option.some.inj (sourceP270L17854S26O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0059.rowP270L17854S26O0 p w inside
  · subst k
    have same : P270L17854S27O0.box = b := Option.some.inj (sourceP270L17854S27O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0059.rowP270L17854S27O0 p w inside
  · subst k
    have same : P270L17854S28O0.box = b := Option.some.inj (sourceP270L17854S28O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0059.rowP270L17854S28O0 p w inside
  · subst k
    have same : P270L17854S29O0.box = b := Option.some.inj (sourceP270L17854S29O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0059.rowP270L17854S29O0 p w inside
  · subst k
    have same : P270L17854S30O0.box = b := Option.some.inj (sourceP270L17854S30O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0059.rowP270L17854S30O0 p w inside
  · subst k
    have same : P270L17854S31O0.box = b := Option.some.inj (sourceP270L17854S31O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0059.rowP270L17854S31O0 p w inside
  · subst k
    have same : P270L17854S32O0.box = b := Option.some.inj (sourceP270L17854S32O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0059.rowP270L17854S32O0 p w inside
  · subst k
    have same : P270L17854S33O0.box = b := Option.some.inj (sourceP270L17854S33O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0059.rowP270L17854S33O0 p w inside
  · subst k
    have same : P270L17854S34O0.box = b := Option.some.inj (sourceP270L17854S34O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0059.rowP270L17854S34O0 p w inside
  · subst k
    have same : P270L17854S35O0.box = b := Option.some.inj (sourceP270L17854S35O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0059.rowP270L17854S35O0 p w inside
  · subst k
    have same : P270L17854S36O0.box = b := Option.some.inj (sourceP270L17854S36O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0059.rowP270L17854S36O0 p w inside
  · subst k
    have same : P270L17854S37O0.box = b := Option.some.inj (sourceP270L17854S37O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0059.rowP270L17854S37O0 p w inside
  · subst k
    have same : P270L17854S38O0.box = b := Option.some.inj (sourceP270L17854S38O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0059.rowP270L17854S38O0 p w inside
  · subst k
    have same : P270L17854S39O0.box = b := Option.some.inj (sourceP270L17854S39O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0059.rowP270L17854S39O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0270Block0059
