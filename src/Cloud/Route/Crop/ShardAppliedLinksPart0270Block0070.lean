import Cloud.Route.Crop.AppliedLinksPart0270Block0070
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0270Block0070
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((270,25354,6,0),P270L25354S6O0.box),((270,25354,7,0),P270L25354S7O0.box),((270,25354,8,0),P270L25354S8O0.box),((270,25354,9,0),P270L25354S9O0.box),((270,25354,10,0),P270L25354S10O0.box),((270,25354,11,0),P270L25354S11O0.box),((270,25354,12,0),P270L25354S12O0.box),((270,25354,13,0),P270L25354S13O0.box),((270,25354,14,0),P270L25354S14O0.box),((270,25354,15,0),P270L25354S15O0.box),((270,25354,16,0),P270L25354S16O0.box),((270,25354,17,0),P270L25354S17O0.box),((270,25354,25,0),P270L25354S25O0.box),((270,25354,26,0),P270L25354S26O0.box),((270,25354,27,0),P270L25354S27O0.box),((270,25354,28,0),P270L25354S28O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP270L25354S6O0 : source (270,25354,6,0) = some P270L25354S6O0.box := by decide +kernel
theorem sourceP270L25354S7O0 : source (270,25354,7,0) = some P270L25354S7O0.box := by decide +kernel
theorem sourceP270L25354S8O0 : source (270,25354,8,0) = some P270L25354S8O0.box := by decide +kernel
theorem sourceP270L25354S9O0 : source (270,25354,9,0) = some P270L25354S9O0.box := by decide +kernel
theorem sourceP270L25354S10O0 : source (270,25354,10,0) = some P270L25354S10O0.box := by decide +kernel
theorem sourceP270L25354S11O0 : source (270,25354,11,0) = some P270L25354S11O0.box := by decide +kernel
theorem sourceP270L25354S12O0 : source (270,25354,12,0) = some P270L25354S12O0.box := by decide +kernel
theorem sourceP270L25354S13O0 : source (270,25354,13,0) = some P270L25354S13O0.box := by decide +kernel
theorem sourceP270L25354S14O0 : source (270,25354,14,0) = some P270L25354S14O0.box := by decide +kernel
theorem sourceP270L25354S15O0 : source (270,25354,15,0) = some P270L25354S15O0.box := by decide +kernel
theorem sourceP270L25354S16O0 : source (270,25354,16,0) = some P270L25354S16O0.box := by decide +kernel
theorem sourceP270L25354S17O0 : source (270,25354,17,0) = some P270L25354S17O0.box := by decide +kernel
theorem sourceP270L25354S25O0 : source (270,25354,25,0) = some P270L25354S25O0.box := by decide +kernel
theorem sourceP270L25354S26O0 : source (270,25354,26,0) = some P270L25354S26O0.box := by decide +kernel
theorem sourceP270L25354S27O0 : source (270,25354,27,0) = some P270L25354S27O0.box := by decide +kernel
theorem sourceP270L25354S28O0 : source (270,25354,28,0) = some P270L25354S28O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (270,25354,6,0) ∨ k = (270,25354,7,0) ∨ k = (270,25354,8,0) ∨ k = (270,25354,9,0) ∨ k = (270,25354,10,0) ∨ k = (270,25354,11,0) ∨ k = (270,25354,12,0) ∨ k = (270,25354,13,0) ∨ k = (270,25354,14,0) ∨ k = (270,25354,15,0) ∨ k = (270,25354,16,0) ∨ k = (270,25354,17,0) ∨ k = (270,25354,25,0) ∨ k = (270,25354,26,0) ∨ k = (270,25354,27,0) ∨ k = (270,25354,28,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0270.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P270L25354S6O0.box = b := Option.some.inj (sourceP270L25354S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0070.rowP270L25354S6O0 p w inside
  · subst k
    have same : P270L25354S7O0.box = b := Option.some.inj (sourceP270L25354S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0070.rowP270L25354S7O0 p w inside
  · subst k
    have same : P270L25354S8O0.box = b := Option.some.inj (sourceP270L25354S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0070.rowP270L25354S8O0 p w inside
  · subst k
    have same : P270L25354S9O0.box = b := Option.some.inj (sourceP270L25354S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0070.rowP270L25354S9O0 p w inside
  · subst k
    have same : P270L25354S10O0.box = b := Option.some.inj (sourceP270L25354S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0070.rowP270L25354S10O0 p w inside
  · subst k
    have same : P270L25354S11O0.box = b := Option.some.inj (sourceP270L25354S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0070.rowP270L25354S11O0 p w inside
  · subst k
    have same : P270L25354S12O0.box = b := Option.some.inj (sourceP270L25354S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0070.rowP270L25354S12O0 p w inside
  · subst k
    have same : P270L25354S13O0.box = b := Option.some.inj (sourceP270L25354S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0070.rowP270L25354S13O0 p w inside
  · subst k
    have same : P270L25354S14O0.box = b := Option.some.inj (sourceP270L25354S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0070.rowP270L25354S14O0 p w inside
  · subst k
    have same : P270L25354S15O0.box = b := Option.some.inj (sourceP270L25354S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0070.rowP270L25354S15O0 p w inside
  · subst k
    have same : P270L25354S16O0.box = b := Option.some.inj (sourceP270L25354S16O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0070.rowP270L25354S16O0 p w inside
  · subst k
    have same : P270L25354S17O0.box = b := Option.some.inj (sourceP270L25354S17O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0070.rowP270L25354S17O0 p w inside
  · subst k
    have same : P270L25354S25O0.box = b := Option.some.inj (sourceP270L25354S25O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0070.rowP270L25354S25O0 p w inside
  · subst k
    have same : P270L25354S26O0.box = b := Option.some.inj (sourceP270L25354S26O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0070.rowP270L25354S26O0 p w inside
  · subst k
    have same : P270L25354S27O0.box = b := Option.some.inj (sourceP270L25354S27O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0070.rowP270L25354S27O0 p w inside
  · subst k
    have same : P270L25354S28O0.box = b := Option.some.inj (sourceP270L25354S28O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0070.rowP270L25354S28O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0270Block0070
