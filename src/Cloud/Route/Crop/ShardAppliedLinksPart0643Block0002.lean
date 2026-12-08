import Cloud.Route.Crop.AppliedLinksPart0643Block0002
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0643Block0002
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((643,2369,0,0),P643L2369S0O0.box),((643,2369,1,0),P643L2369S1O0.box),((643,2369,2,0),P643L2369S2O0.box),((643,2369,4,0),P643L2369S4O0.box),((643,2369,5,0),P643L2369S5O0.box),((643,2460,4,0),P643L2460S4O0.box),((643,2460,5,0),P643L2460S5O0.box),((643,2460,6,0),P643L2460S6O0.box),((643,2460,7,0),P643L2460S7O0.box),((643,2467,0,0),P643L2467S0O0.box),((643,2467,1,0),P643L2467S1O0.box),((643,2487,0,0),P643L2487S0O0.box),((643,2487,1,0),P643L2487S1O0.box),((643,2500,0,0),P643L2500S0O0.box),((643,2500,1,0),P643L2500S1O0.box),((643,2500,2,0),P643L2500S2O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP643L2369S0O0 : source (643,2369,0,0) = some P643L2369S0O0.box := by decide +kernel
theorem sourceP643L2369S1O0 : source (643,2369,1,0) = some P643L2369S1O0.box := by decide +kernel
theorem sourceP643L2369S2O0 : source (643,2369,2,0) = some P643L2369S2O0.box := by decide +kernel
theorem sourceP643L2369S4O0 : source (643,2369,4,0) = some P643L2369S4O0.box := by decide +kernel
theorem sourceP643L2369S5O0 : source (643,2369,5,0) = some P643L2369S5O0.box := by decide +kernel
theorem sourceP643L2460S4O0 : source (643,2460,4,0) = some P643L2460S4O0.box := by decide +kernel
theorem sourceP643L2460S5O0 : source (643,2460,5,0) = some P643L2460S5O0.box := by decide +kernel
theorem sourceP643L2460S6O0 : source (643,2460,6,0) = some P643L2460S6O0.box := by decide +kernel
theorem sourceP643L2460S7O0 : source (643,2460,7,0) = some P643L2460S7O0.box := by decide +kernel
theorem sourceP643L2467S0O0 : source (643,2467,0,0) = some P643L2467S0O0.box := by decide +kernel
theorem sourceP643L2467S1O0 : source (643,2467,1,0) = some P643L2467S1O0.box := by decide +kernel
theorem sourceP643L2487S0O0 : source (643,2487,0,0) = some P643L2487S0O0.box := by decide +kernel
theorem sourceP643L2487S1O0 : source (643,2487,1,0) = some P643L2487S1O0.box := by decide +kernel
theorem sourceP643L2500S0O0 : source (643,2500,0,0) = some P643L2500S0O0.box := by decide +kernel
theorem sourceP643L2500S1O0 : source (643,2500,1,0) = some P643L2500S1O0.box := by decide +kernel
theorem sourceP643L2500S2O0 : source (643,2500,2,0) = some P643L2500S2O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (643,2369,0,0) ∨ k = (643,2369,1,0) ∨ k = (643,2369,2,0) ∨ k = (643,2369,4,0) ∨ k = (643,2369,5,0) ∨ k = (643,2460,4,0) ∨ k = (643,2460,5,0) ∨ k = (643,2460,6,0) ∨ k = (643,2460,7,0) ∨ k = (643,2467,0,0) ∨ k = (643,2467,1,0) ∨ k = (643,2487,0,0) ∨ k = (643,2487,1,0) ∨ k = (643,2500,0,0) ∨ k = (643,2500,1,0) ∨ k = (643,2500,2,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0643.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P643L2369S0O0.box = b := Option.some.inj (sourceP643L2369S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0002.rowP643L2369S0O0 p w inside
  · subst k
    have same : P643L2369S1O0.box = b := Option.some.inj (sourceP643L2369S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0002.rowP643L2369S1O0 p w inside
  · subst k
    have same : P643L2369S2O0.box = b := Option.some.inj (sourceP643L2369S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0002.rowP643L2369S2O0 p w inside
  · subst k
    have same : P643L2369S4O0.box = b := Option.some.inj (sourceP643L2369S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0002.rowP643L2369S4O0 p w inside
  · subst k
    have same : P643L2369S5O0.box = b := Option.some.inj (sourceP643L2369S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0002.rowP643L2369S5O0 p w inside
  · subst k
    have same : P643L2460S4O0.box = b := Option.some.inj (sourceP643L2460S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0002.rowP643L2460S4O0 p w inside
  · subst k
    have same : P643L2460S5O0.box = b := Option.some.inj (sourceP643L2460S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0002.rowP643L2460S5O0 p w inside
  · subst k
    have same : P643L2460S6O0.box = b := Option.some.inj (sourceP643L2460S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0002.rowP643L2460S6O0 p w inside
  · subst k
    have same : P643L2460S7O0.box = b := Option.some.inj (sourceP643L2460S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0002.rowP643L2460S7O0 p w inside
  · subst k
    have same : P643L2467S0O0.box = b := Option.some.inj (sourceP643L2467S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0002.rowP643L2467S0O0 p w inside
  · subst k
    have same : P643L2467S1O0.box = b := Option.some.inj (sourceP643L2467S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0002.rowP643L2467S1O0 p w inside
  · subst k
    have same : P643L2487S0O0.box = b := Option.some.inj (sourceP643L2487S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0002.rowP643L2487S0O0 p w inside
  · subst k
    have same : P643L2487S1O0.box = b := Option.some.inj (sourceP643L2487S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0002.rowP643L2487S1O0 p w inside
  · subst k
    have same : P643L2500S0O0.box = b := Option.some.inj (sourceP643L2500S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0002.rowP643L2500S0O0 p w inside
  · subst k
    have same : P643L2500S1O0.box = b := Option.some.inj (sourceP643L2500S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0002.rowP643L2500S1O0 p w inside
  · subst k
    have same : P643L2500S2O0.box = b := Option.some.inj (sourceP643L2500S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0002.rowP643L2500S2O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0643Block0002
