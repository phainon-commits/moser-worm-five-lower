import Cloud.Route.Crop.AppliedLinksPart0768Block0254
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0254
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,34626,41,0),P768L34626S41O0.box),((768,34626,42,0),P768L34626S42O0.box),((768,34626,43,0),P768L34626S43O0.box),((768,34626,44,0),P768L34626S44O0.box),((768,34627,4,0),P768L34627S4O0.box),((768,34627,9,0),P768L34627S9O0.box),((768,34627,13,0),P768L34627S13O0.box),((768,34627,24,0),P768L34627S24O0.box),((768,34629,0,0),P768L34629S0O0.box),((768,34629,1,0),P768L34629S1O0.box),((768,34629,2,0),P768L34629S2O0.box),((768,34629,6,0),P768L34629S6O0.box),((768,34629,7,0),P768L34629S7O0.box),((768,34629,10,0),P768L34629S10O0.box),((768,34629,15,0),P768L34629S15O0.box),((768,34629,18,0),P768L34629S18O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L34626S41O0 : source (768,34626,41,0) = some P768L34626S41O0.box := by decide +kernel
theorem sourceP768L34626S42O0 : source (768,34626,42,0) = some P768L34626S42O0.box := by decide +kernel
theorem sourceP768L34626S43O0 : source (768,34626,43,0) = some P768L34626S43O0.box := by decide +kernel
theorem sourceP768L34626S44O0 : source (768,34626,44,0) = some P768L34626S44O0.box := by decide +kernel
theorem sourceP768L34627S4O0 : source (768,34627,4,0) = some P768L34627S4O0.box := by decide +kernel
theorem sourceP768L34627S9O0 : source (768,34627,9,0) = some P768L34627S9O0.box := by decide +kernel
theorem sourceP768L34627S13O0 : source (768,34627,13,0) = some P768L34627S13O0.box := by decide +kernel
theorem sourceP768L34627S24O0 : source (768,34627,24,0) = some P768L34627S24O0.box := by decide +kernel
theorem sourceP768L34629S0O0 : source (768,34629,0,0) = some P768L34629S0O0.box := by decide +kernel
theorem sourceP768L34629S1O0 : source (768,34629,1,0) = some P768L34629S1O0.box := by decide +kernel
theorem sourceP768L34629S2O0 : source (768,34629,2,0) = some P768L34629S2O0.box := by decide +kernel
theorem sourceP768L34629S6O0 : source (768,34629,6,0) = some P768L34629S6O0.box := by decide +kernel
theorem sourceP768L34629S7O0 : source (768,34629,7,0) = some P768L34629S7O0.box := by decide +kernel
theorem sourceP768L34629S10O0 : source (768,34629,10,0) = some P768L34629S10O0.box := by decide +kernel
theorem sourceP768L34629S15O0 : source (768,34629,15,0) = some P768L34629S15O0.box := by decide +kernel
theorem sourceP768L34629S18O0 : source (768,34629,18,0) = some P768L34629S18O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,34626,41,0) ∨ k = (768,34626,42,0) ∨ k = (768,34626,43,0) ∨ k = (768,34626,44,0) ∨ k = (768,34627,4,0) ∨ k = (768,34627,9,0) ∨ k = (768,34627,13,0) ∨ k = (768,34627,24,0) ∨ k = (768,34629,0,0) ∨ k = (768,34629,1,0) ∨ k = (768,34629,2,0) ∨ k = (768,34629,6,0) ∨ k = (768,34629,7,0) ∨ k = (768,34629,10,0) ∨ k = (768,34629,15,0) ∨ k = (768,34629,18,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L34626S41O0.box = b := Option.some.inj (sourceP768L34626S41O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0254.rowP768L34626S41O0 p w inside
  · subst k
    have same : P768L34626S42O0.box = b := Option.some.inj (sourceP768L34626S42O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0254.rowP768L34626S42O0 p w inside
  · subst k
    have same : P768L34626S43O0.box = b := Option.some.inj (sourceP768L34626S43O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0254.rowP768L34626S43O0 p w inside
  · subst k
    have same : P768L34626S44O0.box = b := Option.some.inj (sourceP768L34626S44O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0254.rowP768L34626S44O0 p w inside
  · subst k
    have same : P768L34627S4O0.box = b := Option.some.inj (sourceP768L34627S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0254.rowP768L34627S4O0 p w inside
  · subst k
    have same : P768L34627S9O0.box = b := Option.some.inj (sourceP768L34627S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0254.rowP768L34627S9O0 p w inside
  · subst k
    have same : P768L34627S13O0.box = b := Option.some.inj (sourceP768L34627S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0254.rowP768L34627S13O0 p w inside
  · subst k
    have same : P768L34627S24O0.box = b := Option.some.inj (sourceP768L34627S24O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0254.rowP768L34627S24O0 p w inside
  · subst k
    have same : P768L34629S0O0.box = b := Option.some.inj (sourceP768L34629S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0254.rowP768L34629S0O0 p w inside
  · subst k
    have same : P768L34629S1O0.box = b := Option.some.inj (sourceP768L34629S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0254.rowP768L34629S1O0 p w inside
  · subst k
    have same : P768L34629S2O0.box = b := Option.some.inj (sourceP768L34629S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0254.rowP768L34629S2O0 p w inside
  · subst k
    have same : P768L34629S6O0.box = b := Option.some.inj (sourceP768L34629S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0254.rowP768L34629S6O0 p w inside
  · subst k
    have same : P768L34629S7O0.box = b := Option.some.inj (sourceP768L34629S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0254.rowP768L34629S7O0 p w inside
  · subst k
    have same : P768L34629S10O0.box = b := Option.some.inj (sourceP768L34629S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0254.rowP768L34629S10O0 p w inside
  · subst k
    have same : P768L34629S15O0.box = b := Option.some.inj (sourceP768L34629S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0254.rowP768L34629S15O0 p w inside
  · subst k
    have same : P768L34629S18O0.box = b := Option.some.inj (sourceP768L34629S18O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0254.rowP768L34629S18O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0254
