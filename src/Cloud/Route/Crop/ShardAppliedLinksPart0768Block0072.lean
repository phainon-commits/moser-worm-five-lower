import Cloud.Route.Crop.AppliedLinksPart0768Block0072
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0072
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,26548,2,0),P768L26548S2O0.box),((768,26548,6,0),P768L26548S6O0.box),((768,26548,7,0),P768L26548S7O0.box),((768,26551,6,0),P768L26551S6O0.box),((768,26551,7,0),P768L26551S7O0.box),((768,26559,1,0),P768L26559S1O0.box),((768,26559,2,0),P768L26559S2O0.box),((768,26559,5,0),P768L26559S5O0.box),((768,26559,7,0),P768L26559S7O0.box),((768,26560,0,0),P768L26560S0O0.box),((768,26562,1,0),P768L26562S1O0.box),((768,26563,7,0),P768L26563S7O0.box),((768,26570,1,0),P768L26570S1O0.box),((768,26570,5,0),P768L26570S5O0.box),((768,26570,6,0),P768L26570S6O0.box),((768,26570,9,0),P768L26570S9O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L26548S2O0 : source (768,26548,2,0) = some P768L26548S2O0.box := by decide +kernel
theorem sourceP768L26548S6O0 : source (768,26548,6,0) = some P768L26548S6O0.box := by decide +kernel
theorem sourceP768L26548S7O0 : source (768,26548,7,0) = some P768L26548S7O0.box := by decide +kernel
theorem sourceP768L26551S6O0 : source (768,26551,6,0) = some P768L26551S6O0.box := by decide +kernel
theorem sourceP768L26551S7O0 : source (768,26551,7,0) = some P768L26551S7O0.box := by decide +kernel
theorem sourceP768L26559S1O0 : source (768,26559,1,0) = some P768L26559S1O0.box := by decide +kernel
theorem sourceP768L26559S2O0 : source (768,26559,2,0) = some P768L26559S2O0.box := by decide +kernel
theorem sourceP768L26559S5O0 : source (768,26559,5,0) = some P768L26559S5O0.box := by decide +kernel
theorem sourceP768L26559S7O0 : source (768,26559,7,0) = some P768L26559S7O0.box := by decide +kernel
theorem sourceP768L26560S0O0 : source (768,26560,0,0) = some P768L26560S0O0.box := by decide +kernel
theorem sourceP768L26562S1O0 : source (768,26562,1,0) = some P768L26562S1O0.box := by decide +kernel
theorem sourceP768L26563S7O0 : source (768,26563,7,0) = some P768L26563S7O0.box := by decide +kernel
theorem sourceP768L26570S1O0 : source (768,26570,1,0) = some P768L26570S1O0.box := by decide +kernel
theorem sourceP768L26570S5O0 : source (768,26570,5,0) = some P768L26570S5O0.box := by decide +kernel
theorem sourceP768L26570S6O0 : source (768,26570,6,0) = some P768L26570S6O0.box := by decide +kernel
theorem sourceP768L26570S9O0 : source (768,26570,9,0) = some P768L26570S9O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,26548,2,0) ∨ k = (768,26548,6,0) ∨ k = (768,26548,7,0) ∨ k = (768,26551,6,0) ∨ k = (768,26551,7,0) ∨ k = (768,26559,1,0) ∨ k = (768,26559,2,0) ∨ k = (768,26559,5,0) ∨ k = (768,26559,7,0) ∨ k = (768,26560,0,0) ∨ k = (768,26562,1,0) ∨ k = (768,26563,7,0) ∨ k = (768,26570,1,0) ∨ k = (768,26570,5,0) ∨ k = (768,26570,6,0) ∨ k = (768,26570,9,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L26548S2O0.box = b := Option.some.inj (sourceP768L26548S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0072.rowP768L26548S2O0 p w inside
  · subst k
    have same : P768L26548S6O0.box = b := Option.some.inj (sourceP768L26548S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0072.rowP768L26548S6O0 p w inside
  · subst k
    have same : P768L26548S7O0.box = b := Option.some.inj (sourceP768L26548S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0072.rowP768L26548S7O0 p w inside
  · subst k
    have same : P768L26551S6O0.box = b := Option.some.inj (sourceP768L26551S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0072.rowP768L26551S6O0 p w inside
  · subst k
    have same : P768L26551S7O0.box = b := Option.some.inj (sourceP768L26551S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0072.rowP768L26551S7O0 p w inside
  · subst k
    have same : P768L26559S1O0.box = b := Option.some.inj (sourceP768L26559S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0072.rowP768L26559S1O0 p w inside
  · subst k
    have same : P768L26559S2O0.box = b := Option.some.inj (sourceP768L26559S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0072.rowP768L26559S2O0 p w inside
  · subst k
    have same : P768L26559S5O0.box = b := Option.some.inj (sourceP768L26559S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0072.rowP768L26559S5O0 p w inside
  · subst k
    have same : P768L26559S7O0.box = b := Option.some.inj (sourceP768L26559S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0072.rowP768L26559S7O0 p w inside
  · subst k
    have same : P768L26560S0O0.box = b := Option.some.inj (sourceP768L26560S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0072.rowP768L26560S0O0 p w inside
  · subst k
    have same : P768L26562S1O0.box = b := Option.some.inj (sourceP768L26562S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0072.rowP768L26562S1O0 p w inside
  · subst k
    have same : P768L26563S7O0.box = b := Option.some.inj (sourceP768L26563S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0072.rowP768L26563S7O0 p w inside
  · subst k
    have same : P768L26570S1O0.box = b := Option.some.inj (sourceP768L26570S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0072.rowP768L26570S1O0 p w inside
  · subst k
    have same : P768L26570S5O0.box = b := Option.some.inj (sourceP768L26570S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0072.rowP768L26570S5O0 p w inside
  · subst k
    have same : P768L26570S6O0.box = b := Option.some.inj (sourceP768L26570S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0072.rowP768L26570S6O0 p w inside
  · subst k
    have same : P768L26570S9O0.box = b := Option.some.inj (sourceP768L26570S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0072.rowP768L26570S9O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0072
