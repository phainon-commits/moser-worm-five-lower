import Cloud.Route.Crop.AppliedLinksPart0753Block0005
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0753Block0005
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((753,547,0,0),P753L547S0O0.box),((753,547,1,0),P753L547S1O0.box),((753,547,5,0),P753L547S5O0.box),((753,547,6,0),P753L547S6O0.box),((753,547,7,0),P753L547S7O0.box),((753,547,8,0),P753L547S8O0.box),((753,1172,0,0),P753L1172S0O0.box),((753,1172,1,0),P753L1172S1O0.box),((753,1172,5,0),P753L1172S5O0.box),((753,1172,6,0),P753L1172S6O0.box),((753,1280,0,0),P753L1280S0O0.box),((753,1280,1,0),P753L1280S1O0.box),((753,1280,2,0),P753L1280S2O0.box),((753,1290,0,0),P753L1290S0O0.box),((753,1290,1,0),P753L1290S1O0.box),((753,1290,2,0),P753L1290S2O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP753L547S0O0 : source (753,547,0,0) = some P753L547S0O0.box := by decide +kernel
theorem sourceP753L547S1O0 : source (753,547,1,0) = some P753L547S1O0.box := by decide +kernel
theorem sourceP753L547S5O0 : source (753,547,5,0) = some P753L547S5O0.box := by decide +kernel
theorem sourceP753L547S6O0 : source (753,547,6,0) = some P753L547S6O0.box := by decide +kernel
theorem sourceP753L547S7O0 : source (753,547,7,0) = some P753L547S7O0.box := by decide +kernel
theorem sourceP753L547S8O0 : source (753,547,8,0) = some P753L547S8O0.box := by decide +kernel
theorem sourceP753L1172S0O0 : source (753,1172,0,0) = some P753L1172S0O0.box := by decide +kernel
theorem sourceP753L1172S1O0 : source (753,1172,1,0) = some P753L1172S1O0.box := by decide +kernel
theorem sourceP753L1172S5O0 : source (753,1172,5,0) = some P753L1172S5O0.box := by decide +kernel
theorem sourceP753L1172S6O0 : source (753,1172,6,0) = some P753L1172S6O0.box := by decide +kernel
theorem sourceP753L1280S0O0 : source (753,1280,0,0) = some P753L1280S0O0.box := by decide +kernel
theorem sourceP753L1280S1O0 : source (753,1280,1,0) = some P753L1280S1O0.box := by decide +kernel
theorem sourceP753L1280S2O0 : source (753,1280,2,0) = some P753L1280S2O0.box := by decide +kernel
theorem sourceP753L1290S0O0 : source (753,1290,0,0) = some P753L1290S0O0.box := by decide +kernel
theorem sourceP753L1290S1O0 : source (753,1290,1,0) = some P753L1290S1O0.box := by decide +kernel
theorem sourceP753L1290S2O0 : source (753,1290,2,0) = some P753L1290S2O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (753,547,0,0) ∨ k = (753,547,1,0) ∨ k = (753,547,5,0) ∨ k = (753,547,6,0) ∨ k = (753,547,7,0) ∨ k = (753,547,8,0) ∨ k = (753,1172,0,0) ∨ k = (753,1172,1,0) ∨ k = (753,1172,5,0) ∨ k = (753,1172,6,0) ∨ k = (753,1280,0,0) ∨ k = (753,1280,1,0) ∨ k = (753,1280,2,0) ∨ k = (753,1290,0,0) ∨ k = (753,1290,1,0) ∨ k = (753,1290,2,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0753.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P753L547S0O0.box = b := Option.some.inj (sourceP753L547S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0753Block0005.rowP753L547S0O0 p w inside
  · subst k
    have same : P753L547S1O0.box = b := Option.some.inj (sourceP753L547S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0753Block0005.rowP753L547S1O0 p w inside
  · subst k
    have same : P753L547S5O0.box = b := Option.some.inj (sourceP753L547S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0753Block0005.rowP753L547S5O0 p w inside
  · subst k
    have same : P753L547S6O0.box = b := Option.some.inj (sourceP753L547S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0753Block0005.rowP753L547S6O0 p w inside
  · subst k
    have same : P753L547S7O0.box = b := Option.some.inj (sourceP753L547S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0753Block0005.rowP753L547S7O0 p w inside
  · subst k
    have same : P753L547S8O0.box = b := Option.some.inj (sourceP753L547S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0753Block0005.rowP753L547S8O0 p w inside
  · subst k
    have same : P753L1172S0O0.box = b := Option.some.inj (sourceP753L1172S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0753Block0005.rowP753L1172S0O0 p w inside
  · subst k
    have same : P753L1172S1O0.box = b := Option.some.inj (sourceP753L1172S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0753Block0005.rowP753L1172S1O0 p w inside
  · subst k
    have same : P753L1172S5O0.box = b := Option.some.inj (sourceP753L1172S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0753Block0005.rowP753L1172S5O0 p w inside
  · subst k
    have same : P753L1172S6O0.box = b := Option.some.inj (sourceP753L1172S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0753Block0005.rowP753L1172S6O0 p w inside
  · subst k
    have same : P753L1280S0O0.box = b := Option.some.inj (sourceP753L1280S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0753Block0005.rowP753L1280S0O0 p w inside
  · subst k
    have same : P753L1280S1O0.box = b := Option.some.inj (sourceP753L1280S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0753Block0005.rowP753L1280S1O0 p w inside
  · subst k
    have same : P753L1280S2O0.box = b := Option.some.inj (sourceP753L1280S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0753Block0005.rowP753L1280S2O0 p w inside
  · subst k
    have same : P753L1290S0O0.box = b := Option.some.inj (sourceP753L1290S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0753Block0005.rowP753L1290S0O0 p w inside
  · subst k
    have same : P753L1290S1O0.box = b := Option.some.inj (sourceP753L1290S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0753Block0005.rowP753L1290S1O0 p w inside
  · subst k
    have same : P753L1290S2O0.box = b := Option.some.inj (sourceP753L1290S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0753Block0005.rowP753L1290S2O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0753Block0005
