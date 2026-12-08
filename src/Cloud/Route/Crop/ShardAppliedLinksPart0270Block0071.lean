import Cloud.Route.Crop.AppliedLinksPart0270Block0071
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0270Block0071
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((270,25354,29,0),P270L25354S29O0.box),((270,25354,30,0),P270L25354S30O0.box),((270,25354,31,0),P270L25354S31O0.box),((270,25354,32,0),P270L25354S32O0.box),((270,25354,33,0),P270L25354S33O0.box),((270,25354,34,0),P270L25354S34O0.box),((270,25354,35,0),P270L25354S35O0.box),((270,25354,36,0),P270L25354S36O0.box),((270,25354,37,0),P270L25354S37O0.box),((270,25354,38,0),P270L25354S38O0.box),((270,25354,39,0),P270L25354S39O0.box),((270,25354,40,0),P270L25354S40O0.box),((270,25354,41,0),P270L25354S41O0.box),((270,25354,42,0),P270L25354S42O0.box),((270,25354,43,0),P270L25354S43O0.box),((270,25354,44,0),P270L25354S44O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP270L25354S29O0 : source (270,25354,29,0) = some P270L25354S29O0.box := by decide +kernel
theorem sourceP270L25354S30O0 : source (270,25354,30,0) = some P270L25354S30O0.box := by decide +kernel
theorem sourceP270L25354S31O0 : source (270,25354,31,0) = some P270L25354S31O0.box := by decide +kernel
theorem sourceP270L25354S32O0 : source (270,25354,32,0) = some P270L25354S32O0.box := by decide +kernel
theorem sourceP270L25354S33O0 : source (270,25354,33,0) = some P270L25354S33O0.box := by decide +kernel
theorem sourceP270L25354S34O0 : source (270,25354,34,0) = some P270L25354S34O0.box := by decide +kernel
theorem sourceP270L25354S35O0 : source (270,25354,35,0) = some P270L25354S35O0.box := by decide +kernel
theorem sourceP270L25354S36O0 : source (270,25354,36,0) = some P270L25354S36O0.box := by decide +kernel
theorem sourceP270L25354S37O0 : source (270,25354,37,0) = some P270L25354S37O0.box := by decide +kernel
theorem sourceP270L25354S38O0 : source (270,25354,38,0) = some P270L25354S38O0.box := by decide +kernel
theorem sourceP270L25354S39O0 : source (270,25354,39,0) = some P270L25354S39O0.box := by decide +kernel
theorem sourceP270L25354S40O0 : source (270,25354,40,0) = some P270L25354S40O0.box := by decide +kernel
theorem sourceP270L25354S41O0 : source (270,25354,41,0) = some P270L25354S41O0.box := by decide +kernel
theorem sourceP270L25354S42O0 : source (270,25354,42,0) = some P270L25354S42O0.box := by decide +kernel
theorem sourceP270L25354S43O0 : source (270,25354,43,0) = some P270L25354S43O0.box := by decide +kernel
theorem sourceP270L25354S44O0 : source (270,25354,44,0) = some P270L25354S44O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (270,25354,29,0) ∨ k = (270,25354,30,0) ∨ k = (270,25354,31,0) ∨ k = (270,25354,32,0) ∨ k = (270,25354,33,0) ∨ k = (270,25354,34,0) ∨ k = (270,25354,35,0) ∨ k = (270,25354,36,0) ∨ k = (270,25354,37,0) ∨ k = (270,25354,38,0) ∨ k = (270,25354,39,0) ∨ k = (270,25354,40,0) ∨ k = (270,25354,41,0) ∨ k = (270,25354,42,0) ∨ k = (270,25354,43,0) ∨ k = (270,25354,44,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0270.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P270L25354S29O0.box = b := Option.some.inj (sourceP270L25354S29O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0071.rowP270L25354S29O0 p w inside
  · subst k
    have same : P270L25354S30O0.box = b := Option.some.inj (sourceP270L25354S30O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0071.rowP270L25354S30O0 p w inside
  · subst k
    have same : P270L25354S31O0.box = b := Option.some.inj (sourceP270L25354S31O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0071.rowP270L25354S31O0 p w inside
  · subst k
    have same : P270L25354S32O0.box = b := Option.some.inj (sourceP270L25354S32O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0071.rowP270L25354S32O0 p w inside
  · subst k
    have same : P270L25354S33O0.box = b := Option.some.inj (sourceP270L25354S33O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0071.rowP270L25354S33O0 p w inside
  · subst k
    have same : P270L25354S34O0.box = b := Option.some.inj (sourceP270L25354S34O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0071.rowP270L25354S34O0 p w inside
  · subst k
    have same : P270L25354S35O0.box = b := Option.some.inj (sourceP270L25354S35O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0071.rowP270L25354S35O0 p w inside
  · subst k
    have same : P270L25354S36O0.box = b := Option.some.inj (sourceP270L25354S36O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0071.rowP270L25354S36O0 p w inside
  · subst k
    have same : P270L25354S37O0.box = b := Option.some.inj (sourceP270L25354S37O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0071.rowP270L25354S37O0 p w inside
  · subst k
    have same : P270L25354S38O0.box = b := Option.some.inj (sourceP270L25354S38O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0071.rowP270L25354S38O0 p w inside
  · subst k
    have same : P270L25354S39O0.box = b := Option.some.inj (sourceP270L25354S39O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0071.rowP270L25354S39O0 p w inside
  · subst k
    have same : P270L25354S40O0.box = b := Option.some.inj (sourceP270L25354S40O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0071.rowP270L25354S40O0 p w inside
  · subst k
    have same : P270L25354S41O0.box = b := Option.some.inj (sourceP270L25354S41O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0071.rowP270L25354S41O0 p w inside
  · subst k
    have same : P270L25354S42O0.box = b := Option.some.inj (sourceP270L25354S42O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0071.rowP270L25354S42O0 p w inside
  · subst k
    have same : P270L25354S43O0.box = b := Option.some.inj (sourceP270L25354S43O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0071.rowP270L25354S43O0 p w inside
  · subst k
    have same : P270L25354S44O0.box = b := Option.some.inj (sourceP270L25354S44O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0071.rowP270L25354S44O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0270Block0071
