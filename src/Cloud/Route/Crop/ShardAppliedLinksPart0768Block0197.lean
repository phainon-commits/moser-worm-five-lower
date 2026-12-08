import Cloud.Route.Crop.AppliedLinksPart0768Block0197
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0197
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,29365,1,0),P768L29365S1O0.box),((768,29395,5,0),P768L29395S5O0.box),((768,29395,6,0),P768L29395S6O0.box),((768,29395,9,0),P768L29395S9O0.box),((768,29414,1,0),P768L29414S1O0.box),((768,29414,9,0),P768L29414S9O0.box),((768,29414,10,0),P768L29414S10O0.box),((768,29414,11,0),P768L29414S11O0.box),((768,29414,15,0),P768L29414S15O0.box),((768,29414,16,0),P768L29414S16O0.box),((768,29423,0,0),P768L29423S0O0.box),((768,29428,1,0),P768L29428S1O0.box),((768,29444,1,0),P768L29444S1O0.box),((768,29444,12,0),P768L29444S12O0.box),((768,29444,13,0),P768L29444S13O0.box),((768,29449,0,0),P768L29449S0O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L29365S1O0 : source (768,29365,1,0) = some P768L29365S1O0.box := by decide +kernel
theorem sourceP768L29395S5O0 : source (768,29395,5,0) = some P768L29395S5O0.box := by decide +kernel
theorem sourceP768L29395S6O0 : source (768,29395,6,0) = some P768L29395S6O0.box := by decide +kernel
theorem sourceP768L29395S9O0 : source (768,29395,9,0) = some P768L29395S9O0.box := by decide +kernel
theorem sourceP768L29414S1O0 : source (768,29414,1,0) = some P768L29414S1O0.box := by decide +kernel
theorem sourceP768L29414S9O0 : source (768,29414,9,0) = some P768L29414S9O0.box := by decide +kernel
theorem sourceP768L29414S10O0 : source (768,29414,10,0) = some P768L29414S10O0.box := by decide +kernel
theorem sourceP768L29414S11O0 : source (768,29414,11,0) = some P768L29414S11O0.box := by decide +kernel
theorem sourceP768L29414S15O0 : source (768,29414,15,0) = some P768L29414S15O0.box := by decide +kernel
theorem sourceP768L29414S16O0 : source (768,29414,16,0) = some P768L29414S16O0.box := by decide +kernel
theorem sourceP768L29423S0O0 : source (768,29423,0,0) = some P768L29423S0O0.box := by decide +kernel
theorem sourceP768L29428S1O0 : source (768,29428,1,0) = some P768L29428S1O0.box := by decide +kernel
theorem sourceP768L29444S1O0 : source (768,29444,1,0) = some P768L29444S1O0.box := by decide +kernel
theorem sourceP768L29444S12O0 : source (768,29444,12,0) = some P768L29444S12O0.box := by decide +kernel
theorem sourceP768L29444S13O0 : source (768,29444,13,0) = some P768L29444S13O0.box := by decide +kernel
theorem sourceP768L29449S0O0 : source (768,29449,0,0) = some P768L29449S0O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,29365,1,0) ∨ k = (768,29395,5,0) ∨ k = (768,29395,6,0) ∨ k = (768,29395,9,0) ∨ k = (768,29414,1,0) ∨ k = (768,29414,9,0) ∨ k = (768,29414,10,0) ∨ k = (768,29414,11,0) ∨ k = (768,29414,15,0) ∨ k = (768,29414,16,0) ∨ k = (768,29423,0,0) ∨ k = (768,29428,1,0) ∨ k = (768,29444,1,0) ∨ k = (768,29444,12,0) ∨ k = (768,29444,13,0) ∨ k = (768,29449,0,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L29365S1O0.box = b := Option.some.inj (sourceP768L29365S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0197.rowP768L29365S1O0 p w inside
  · subst k
    have same : P768L29395S5O0.box = b := Option.some.inj (sourceP768L29395S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0197.rowP768L29395S5O0 p w inside
  · subst k
    have same : P768L29395S6O0.box = b := Option.some.inj (sourceP768L29395S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0197.rowP768L29395S6O0 p w inside
  · subst k
    have same : P768L29395S9O0.box = b := Option.some.inj (sourceP768L29395S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0197.rowP768L29395S9O0 p w inside
  · subst k
    have same : P768L29414S1O0.box = b := Option.some.inj (sourceP768L29414S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0197.rowP768L29414S1O0 p w inside
  · subst k
    have same : P768L29414S9O0.box = b := Option.some.inj (sourceP768L29414S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0197.rowP768L29414S9O0 p w inside
  · subst k
    have same : P768L29414S10O0.box = b := Option.some.inj (sourceP768L29414S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0197.rowP768L29414S10O0 p w inside
  · subst k
    have same : P768L29414S11O0.box = b := Option.some.inj (sourceP768L29414S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0197.rowP768L29414S11O0 p w inside
  · subst k
    have same : P768L29414S15O0.box = b := Option.some.inj (sourceP768L29414S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0197.rowP768L29414S15O0 p w inside
  · subst k
    have same : P768L29414S16O0.box = b := Option.some.inj (sourceP768L29414S16O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0197.rowP768L29414S16O0 p w inside
  · subst k
    have same : P768L29423S0O0.box = b := Option.some.inj (sourceP768L29423S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0197.rowP768L29423S0O0 p w inside
  · subst k
    have same : P768L29428S1O0.box = b := Option.some.inj (sourceP768L29428S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0197.rowP768L29428S1O0 p w inside
  · subst k
    have same : P768L29444S1O0.box = b := Option.some.inj (sourceP768L29444S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0197.rowP768L29444S1O0 p w inside
  · subst k
    have same : P768L29444S12O0.box = b := Option.some.inj (sourceP768L29444S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0197.rowP768L29444S12O0 p w inside
  · subst k
    have same : P768L29444S13O0.box = b := Option.some.inj (sourceP768L29444S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0197.rowP768L29444S13O0 p w inside
  · subst k
    have same : P768L29449S0O0.box = b := Option.some.inj (sourceP768L29449S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0197.rowP768L29449S0O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0197
