import Cloud.Route.Crop.AppliedLinksPart0270Block0024
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0270Block0024
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((270,8133,9,0),P270L8133S9O0.box),((270,8133,10,0),P270L8133S10O0.box),((270,8137,27,0),P270L8137S27O0.box),((270,8137,37,0),P270L8137S37O0.box),((270,8138,8,0),P270L8138S8O0.box),((270,8155,4,0),P270L8155S4O0.box),((270,8159,6,0),P270L8159S6O0.box),((270,8166,9,0),P270L8166S9O0.box),((270,8166,13,0),P270L8166S13O0.box),((270,8166,15,0),P270L8166S15O0.box),((270,8166,17,0),P270L8166S17O0.box),((270,8166,18,0),P270L8166S18O0.box),((270,8169,0,0),P270L8169S0O0.box),((270,8187,0,0),P270L8187S0O0.box),((270,8187,1,0),P270L8187S1O0.box),((270,8188,0,0),P270L8188S0O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP270L8133S9O0 : source (270,8133,9,0) = some P270L8133S9O0.box := by decide +kernel
theorem sourceP270L8133S10O0 : source (270,8133,10,0) = some P270L8133S10O0.box := by decide +kernel
theorem sourceP270L8137S27O0 : source (270,8137,27,0) = some P270L8137S27O0.box := by decide +kernel
theorem sourceP270L8137S37O0 : source (270,8137,37,0) = some P270L8137S37O0.box := by decide +kernel
theorem sourceP270L8138S8O0 : source (270,8138,8,0) = some P270L8138S8O0.box := by decide +kernel
theorem sourceP270L8155S4O0 : source (270,8155,4,0) = some P270L8155S4O0.box := by decide +kernel
theorem sourceP270L8159S6O0 : source (270,8159,6,0) = some P270L8159S6O0.box := by decide +kernel
theorem sourceP270L8166S9O0 : source (270,8166,9,0) = some P270L8166S9O0.box := by decide +kernel
theorem sourceP270L8166S13O0 : source (270,8166,13,0) = some P270L8166S13O0.box := by decide +kernel
theorem sourceP270L8166S15O0 : source (270,8166,15,0) = some P270L8166S15O0.box := by decide +kernel
theorem sourceP270L8166S17O0 : source (270,8166,17,0) = some P270L8166S17O0.box := by decide +kernel
theorem sourceP270L8166S18O0 : source (270,8166,18,0) = some P270L8166S18O0.box := by decide +kernel
theorem sourceP270L8169S0O0 : source (270,8169,0,0) = some P270L8169S0O0.box := by decide +kernel
theorem sourceP270L8187S0O0 : source (270,8187,0,0) = some P270L8187S0O0.box := by decide +kernel
theorem sourceP270L8187S1O0 : source (270,8187,1,0) = some P270L8187S1O0.box := by decide +kernel
theorem sourceP270L8188S0O0 : source (270,8188,0,0) = some P270L8188S0O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (270,8133,9,0) ∨ k = (270,8133,10,0) ∨ k = (270,8137,27,0) ∨ k = (270,8137,37,0) ∨ k = (270,8138,8,0) ∨ k = (270,8155,4,0) ∨ k = (270,8159,6,0) ∨ k = (270,8166,9,0) ∨ k = (270,8166,13,0) ∨ k = (270,8166,15,0) ∨ k = (270,8166,17,0) ∨ k = (270,8166,18,0) ∨ k = (270,8169,0,0) ∨ k = (270,8187,0,0) ∨ k = (270,8187,1,0) ∨ k = (270,8188,0,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0270.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P270L8133S9O0.box = b := Option.some.inj (sourceP270L8133S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0024.rowP270L8133S9O0 p w inside
  · subst k
    have same : P270L8133S10O0.box = b := Option.some.inj (sourceP270L8133S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0024.rowP270L8133S10O0 p w inside
  · subst k
    have same : P270L8137S27O0.box = b := Option.some.inj (sourceP270L8137S27O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0024.rowP270L8137S27O0 p w inside
  · subst k
    have same : P270L8137S37O0.box = b := Option.some.inj (sourceP270L8137S37O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0024.rowP270L8137S37O0 p w inside
  · subst k
    have same : P270L8138S8O0.box = b := Option.some.inj (sourceP270L8138S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0024.rowP270L8138S8O0 p w inside
  · subst k
    have same : P270L8155S4O0.box = b := Option.some.inj (sourceP270L8155S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0024.rowP270L8155S4O0 p w inside
  · subst k
    have same : P270L8159S6O0.box = b := Option.some.inj (sourceP270L8159S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0024.rowP270L8159S6O0 p w inside
  · subst k
    have same : P270L8166S9O0.box = b := Option.some.inj (sourceP270L8166S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0024.rowP270L8166S9O0 p w inside
  · subst k
    have same : P270L8166S13O0.box = b := Option.some.inj (sourceP270L8166S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0024.rowP270L8166S13O0 p w inside
  · subst k
    have same : P270L8166S15O0.box = b := Option.some.inj (sourceP270L8166S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0024.rowP270L8166S15O0 p w inside
  · subst k
    have same : P270L8166S17O0.box = b := Option.some.inj (sourceP270L8166S17O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0024.rowP270L8166S17O0 p w inside
  · subst k
    have same : P270L8166S18O0.box = b := Option.some.inj (sourceP270L8166S18O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0024.rowP270L8166S18O0 p w inside
  · subst k
    have same : P270L8169S0O0.box = b := Option.some.inj (sourceP270L8169S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0024.rowP270L8169S0O0 p w inside
  · subst k
    have same : P270L8187S0O0.box = b := Option.some.inj (sourceP270L8187S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0024.rowP270L8187S0O0 p w inside
  · subst k
    have same : P270L8187S1O0.box = b := Option.some.inj (sourceP270L8187S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0024.rowP270L8187S1O0 p w inside
  · subst k
    have same : P270L8188S0O0.box = b := Option.some.inj (sourceP270L8188S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0024.rowP270L8188S0O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0270Block0024
