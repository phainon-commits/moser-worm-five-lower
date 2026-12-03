import Cloud.Route.Crop.AppliedLinksPart0768Block0193
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0193
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,29250,9,0),P768L29250S9O0.box),((768,29250,11,0),P768L29250S11O0.box),((768,29250,12,0),P768L29250S12O0.box),((768,29250,13,0),P768L29250S13O0.box),((768,29265,2,0),P768L29265S2O0.box),((768,29267,1,0),P768L29267S1O0.box),((768,29273,9,0),P768L29273S9O0.box),((768,29277,0,0),P768L29277S0O0.box),((768,29277,2,0),P768L29277S2O0.box),((768,29278,7,0),P768L29278S7O0.box),((768,29278,10,0),P768L29278S10O0.box),((768,29282,9,0),P768L29282S9O0.box),((768,29282,12,0),P768L29282S12O0.box),((768,29287,10,0),P768L29287S10O0.box),((768,29287,13,0),P768L29287S13O0.box),((768,29288,0,0),P768L29288S0O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L29250S9O0 : source (768,29250,9,0) = some P768L29250S9O0.box := by decide +kernel
theorem sourceP768L29250S11O0 : source (768,29250,11,0) = some P768L29250S11O0.box := by decide +kernel
theorem sourceP768L29250S12O0 : source (768,29250,12,0) = some P768L29250S12O0.box := by decide +kernel
theorem sourceP768L29250S13O0 : source (768,29250,13,0) = some P768L29250S13O0.box := by decide +kernel
theorem sourceP768L29265S2O0 : source (768,29265,2,0) = some P768L29265S2O0.box := by decide +kernel
theorem sourceP768L29267S1O0 : source (768,29267,1,0) = some P768L29267S1O0.box := by decide +kernel
theorem sourceP768L29273S9O0 : source (768,29273,9,0) = some P768L29273S9O0.box := by decide +kernel
theorem sourceP768L29277S0O0 : source (768,29277,0,0) = some P768L29277S0O0.box := by decide +kernel
theorem sourceP768L29277S2O0 : source (768,29277,2,0) = some P768L29277S2O0.box := by decide +kernel
theorem sourceP768L29278S7O0 : source (768,29278,7,0) = some P768L29278S7O0.box := by decide +kernel
theorem sourceP768L29278S10O0 : source (768,29278,10,0) = some P768L29278S10O0.box := by decide +kernel
theorem sourceP768L29282S9O0 : source (768,29282,9,0) = some P768L29282S9O0.box := by decide +kernel
theorem sourceP768L29282S12O0 : source (768,29282,12,0) = some P768L29282S12O0.box := by decide +kernel
theorem sourceP768L29287S10O0 : source (768,29287,10,0) = some P768L29287S10O0.box := by decide +kernel
theorem sourceP768L29287S13O0 : source (768,29287,13,0) = some P768L29287S13O0.box := by decide +kernel
theorem sourceP768L29288S0O0 : source (768,29288,0,0) = some P768L29288S0O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,29250,9,0) ∨ k = (768,29250,11,0) ∨ k = (768,29250,12,0) ∨ k = (768,29250,13,0) ∨ k = (768,29265,2,0) ∨ k = (768,29267,1,0) ∨ k = (768,29273,9,0) ∨ k = (768,29277,0,0) ∨ k = (768,29277,2,0) ∨ k = (768,29278,7,0) ∨ k = (768,29278,10,0) ∨ k = (768,29282,9,0) ∨ k = (768,29282,12,0) ∨ k = (768,29287,10,0) ∨ k = (768,29287,13,0) ∨ k = (768,29288,0,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L29250S9O0.box = b := Option.some.inj (sourceP768L29250S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0193.rowP768L29250S9O0 p w inside
  · subst k
    have same : P768L29250S11O0.box = b := Option.some.inj (sourceP768L29250S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0193.rowP768L29250S11O0 p w inside
  · subst k
    have same : P768L29250S12O0.box = b := Option.some.inj (sourceP768L29250S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0193.rowP768L29250S12O0 p w inside
  · subst k
    have same : P768L29250S13O0.box = b := Option.some.inj (sourceP768L29250S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0193.rowP768L29250S13O0 p w inside
  · subst k
    have same : P768L29265S2O0.box = b := Option.some.inj (sourceP768L29265S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0193.rowP768L29265S2O0 p w inside
  · subst k
    have same : P768L29267S1O0.box = b := Option.some.inj (sourceP768L29267S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0193.rowP768L29267S1O0 p w inside
  · subst k
    have same : P768L29273S9O0.box = b := Option.some.inj (sourceP768L29273S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0193.rowP768L29273S9O0 p w inside
  · subst k
    have same : P768L29277S0O0.box = b := Option.some.inj (sourceP768L29277S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0193.rowP768L29277S0O0 p w inside
  · subst k
    have same : P768L29277S2O0.box = b := Option.some.inj (sourceP768L29277S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0193.rowP768L29277S2O0 p w inside
  · subst k
    have same : P768L29278S7O0.box = b := Option.some.inj (sourceP768L29278S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0193.rowP768L29278S7O0 p w inside
  · subst k
    have same : P768L29278S10O0.box = b := Option.some.inj (sourceP768L29278S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0193.rowP768L29278S10O0 p w inside
  · subst k
    have same : P768L29282S9O0.box = b := Option.some.inj (sourceP768L29282S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0193.rowP768L29282S9O0 p w inside
  · subst k
    have same : P768L29282S12O0.box = b := Option.some.inj (sourceP768L29282S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0193.rowP768L29282S12O0 p w inside
  · subst k
    have same : P768L29287S10O0.box = b := Option.some.inj (sourceP768L29287S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0193.rowP768L29287S10O0 p w inside
  · subst k
    have same : P768L29287S13O0.box = b := Option.some.inj (sourceP768L29287S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0193.rowP768L29287S13O0 p w inside
  · subst k
    have same : P768L29288S0O0.box = b := Option.some.inj (sourceP768L29288S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0193.rowP768L29288S0O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0193
