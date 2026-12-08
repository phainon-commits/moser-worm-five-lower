import Cloud.Route.Crop.AppliedLinksPart0270Block0060
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0270Block0060
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((270,17918,0,0),P270L17918S0O0.box),((270,17918,1,0),P270L17918S1O0.box),((270,17947,0,0),P270L17947S0O0.box),((270,17947,1,0),P270L17947S1O0.box),((270,17947,2,0),P270L17947S2O0.box),((270,17947,5,0),P270L17947S5O0.box),((270,17947,6,0),P270L17947S6O0.box),((270,17947,7,0),P270L17947S7O0.box),((270,17947,8,0),P270L17947S8O0.box),((270,17947,9,0),P270L17947S9O0.box),((270,17947,10,0),P270L17947S10O0.box),((270,17947,11,0),P270L17947S11O0.box),((270,17947,12,0),P270L17947S12O0.box),((270,17947,13,0),P270L17947S13O0.box),((270,17947,14,0),P270L17947S14O0.box),((270,17947,15,0),P270L17947S15O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP270L17918S0O0 : source (270,17918,0,0) = some P270L17918S0O0.box := by decide +kernel
theorem sourceP270L17918S1O0 : source (270,17918,1,0) = some P270L17918S1O0.box := by decide +kernel
theorem sourceP270L17947S0O0 : source (270,17947,0,0) = some P270L17947S0O0.box := by decide +kernel
theorem sourceP270L17947S1O0 : source (270,17947,1,0) = some P270L17947S1O0.box := by decide +kernel
theorem sourceP270L17947S2O0 : source (270,17947,2,0) = some P270L17947S2O0.box := by decide +kernel
theorem sourceP270L17947S5O0 : source (270,17947,5,0) = some P270L17947S5O0.box := by decide +kernel
theorem sourceP270L17947S6O0 : source (270,17947,6,0) = some P270L17947S6O0.box := by decide +kernel
theorem sourceP270L17947S7O0 : source (270,17947,7,0) = some P270L17947S7O0.box := by decide +kernel
theorem sourceP270L17947S8O0 : source (270,17947,8,0) = some P270L17947S8O0.box := by decide +kernel
theorem sourceP270L17947S9O0 : source (270,17947,9,0) = some P270L17947S9O0.box := by decide +kernel
theorem sourceP270L17947S10O0 : source (270,17947,10,0) = some P270L17947S10O0.box := by decide +kernel
theorem sourceP270L17947S11O0 : source (270,17947,11,0) = some P270L17947S11O0.box := by decide +kernel
theorem sourceP270L17947S12O0 : source (270,17947,12,0) = some P270L17947S12O0.box := by decide +kernel
theorem sourceP270L17947S13O0 : source (270,17947,13,0) = some P270L17947S13O0.box := by decide +kernel
theorem sourceP270L17947S14O0 : source (270,17947,14,0) = some P270L17947S14O0.box := by decide +kernel
theorem sourceP270L17947S15O0 : source (270,17947,15,0) = some P270L17947S15O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (270,17918,0,0) ∨ k = (270,17918,1,0) ∨ k = (270,17947,0,0) ∨ k = (270,17947,1,0) ∨ k = (270,17947,2,0) ∨ k = (270,17947,5,0) ∨ k = (270,17947,6,0) ∨ k = (270,17947,7,0) ∨ k = (270,17947,8,0) ∨ k = (270,17947,9,0) ∨ k = (270,17947,10,0) ∨ k = (270,17947,11,0) ∨ k = (270,17947,12,0) ∨ k = (270,17947,13,0) ∨ k = (270,17947,14,0) ∨ k = (270,17947,15,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0270.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P270L17918S0O0.box = b := Option.some.inj (sourceP270L17918S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0060.rowP270L17918S0O0 p w inside
  · subst k
    have same : P270L17918S1O0.box = b := Option.some.inj (sourceP270L17918S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0060.rowP270L17918S1O0 p w inside
  · subst k
    have same : P270L17947S0O0.box = b := Option.some.inj (sourceP270L17947S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0060.rowP270L17947S0O0 p w inside
  · subst k
    have same : P270L17947S1O0.box = b := Option.some.inj (sourceP270L17947S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0060.rowP270L17947S1O0 p w inside
  · subst k
    have same : P270L17947S2O0.box = b := Option.some.inj (sourceP270L17947S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0060.rowP270L17947S2O0 p w inside
  · subst k
    have same : P270L17947S5O0.box = b := Option.some.inj (sourceP270L17947S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0060.rowP270L17947S5O0 p w inside
  · subst k
    have same : P270L17947S6O0.box = b := Option.some.inj (sourceP270L17947S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0060.rowP270L17947S6O0 p w inside
  · subst k
    have same : P270L17947S7O0.box = b := Option.some.inj (sourceP270L17947S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0060.rowP270L17947S7O0 p w inside
  · subst k
    have same : P270L17947S8O0.box = b := Option.some.inj (sourceP270L17947S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0060.rowP270L17947S8O0 p w inside
  · subst k
    have same : P270L17947S9O0.box = b := Option.some.inj (sourceP270L17947S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0060.rowP270L17947S9O0 p w inside
  · subst k
    have same : P270L17947S10O0.box = b := Option.some.inj (sourceP270L17947S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0060.rowP270L17947S10O0 p w inside
  · subst k
    have same : P270L17947S11O0.box = b := Option.some.inj (sourceP270L17947S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0060.rowP270L17947S11O0 p w inside
  · subst k
    have same : P270L17947S12O0.box = b := Option.some.inj (sourceP270L17947S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0060.rowP270L17947S12O0 p w inside
  · subst k
    have same : P270L17947S13O0.box = b := Option.some.inj (sourceP270L17947S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0060.rowP270L17947S13O0 p w inside
  · subst k
    have same : P270L17947S14O0.box = b := Option.some.inj (sourceP270L17947S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0060.rowP270L17947S14O0 p w inside
  · subst k
    have same : P270L17947S15O0.box = b := Option.some.inj (sourceP270L17947S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0060.rowP270L17947S15O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0270Block0060
