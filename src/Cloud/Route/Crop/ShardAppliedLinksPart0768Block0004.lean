import Cloud.Route.Crop.AppliedLinksPart0768Block0004
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0004
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,2089,0,0),P768L2089S0O0.box),((768,2089,1,0),P768L2089S1O0.box),((768,2147,1,0),P768L2147S1O0.box),((768,2147,2,0),P768L2147S2O0.box),((768,2147,4,0),P768L2147S4O0.box),((768,2246,0,0),P768L2246S0O0.box),((768,2356,0,0),P768L2356S0O0.box),((768,2356,1,0),P768L2356S1O0.box),((768,2356,2,0),P768L2356S2O0.box),((768,2392,0,0),P768L2392S0O0.box),((768,2392,1,0),P768L2392S1O0.box),((768,2417,0,0),P768L2417S0O0.box),((768,2768,0,0),P768L2768S0O0.box),((768,2768,1,0),P768L2768S1O0.box),((768,2768,2,0),P768L2768S2O0.box),((768,2779,0,0),P768L2779S0O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L2089S0O0 : source (768,2089,0,0) = some P768L2089S0O0.box := by decide +kernel
theorem sourceP768L2089S1O0 : source (768,2089,1,0) = some P768L2089S1O0.box := by decide +kernel
theorem sourceP768L2147S1O0 : source (768,2147,1,0) = some P768L2147S1O0.box := by decide +kernel
theorem sourceP768L2147S2O0 : source (768,2147,2,0) = some P768L2147S2O0.box := by decide +kernel
theorem sourceP768L2147S4O0 : source (768,2147,4,0) = some P768L2147S4O0.box := by decide +kernel
theorem sourceP768L2246S0O0 : source (768,2246,0,0) = some P768L2246S0O0.box := by decide +kernel
theorem sourceP768L2356S0O0 : source (768,2356,0,0) = some P768L2356S0O0.box := by decide +kernel
theorem sourceP768L2356S1O0 : source (768,2356,1,0) = some P768L2356S1O0.box := by decide +kernel
theorem sourceP768L2356S2O0 : source (768,2356,2,0) = some P768L2356S2O0.box := by decide +kernel
theorem sourceP768L2392S0O0 : source (768,2392,0,0) = some P768L2392S0O0.box := by decide +kernel
theorem sourceP768L2392S1O0 : source (768,2392,1,0) = some P768L2392S1O0.box := by decide +kernel
theorem sourceP768L2417S0O0 : source (768,2417,0,0) = some P768L2417S0O0.box := by decide +kernel
theorem sourceP768L2768S0O0 : source (768,2768,0,0) = some P768L2768S0O0.box := by decide +kernel
theorem sourceP768L2768S1O0 : source (768,2768,1,0) = some P768L2768S1O0.box := by decide +kernel
theorem sourceP768L2768S2O0 : source (768,2768,2,0) = some P768L2768S2O0.box := by decide +kernel
theorem sourceP768L2779S0O0 : source (768,2779,0,0) = some P768L2779S0O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,2089,0,0) ∨ k = (768,2089,1,0) ∨ k = (768,2147,1,0) ∨ k = (768,2147,2,0) ∨ k = (768,2147,4,0) ∨ k = (768,2246,0,0) ∨ k = (768,2356,0,0) ∨ k = (768,2356,1,0) ∨ k = (768,2356,2,0) ∨ k = (768,2392,0,0) ∨ k = (768,2392,1,0) ∨ k = (768,2417,0,0) ∨ k = (768,2768,0,0) ∨ k = (768,2768,1,0) ∨ k = (768,2768,2,0) ∨ k = (768,2779,0,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L2089S0O0.box = b := Option.some.inj (sourceP768L2089S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0004.rowP768L2089S0O0 p w inside
  · subst k
    have same : P768L2089S1O0.box = b := Option.some.inj (sourceP768L2089S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0004.rowP768L2089S1O0 p w inside
  · subst k
    have same : P768L2147S1O0.box = b := Option.some.inj (sourceP768L2147S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0004.rowP768L2147S1O0 p w inside
  · subst k
    have same : P768L2147S2O0.box = b := Option.some.inj (sourceP768L2147S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0004.rowP768L2147S2O0 p w inside
  · subst k
    have same : P768L2147S4O0.box = b := Option.some.inj (sourceP768L2147S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0004.rowP768L2147S4O0 p w inside
  · subst k
    have same : P768L2246S0O0.box = b := Option.some.inj (sourceP768L2246S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0004.rowP768L2246S0O0 p w inside
  · subst k
    have same : P768L2356S0O0.box = b := Option.some.inj (sourceP768L2356S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0004.rowP768L2356S0O0 p w inside
  · subst k
    have same : P768L2356S1O0.box = b := Option.some.inj (sourceP768L2356S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0004.rowP768L2356S1O0 p w inside
  · subst k
    have same : P768L2356S2O0.box = b := Option.some.inj (sourceP768L2356S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0004.rowP768L2356S2O0 p w inside
  · subst k
    have same : P768L2392S0O0.box = b := Option.some.inj (sourceP768L2392S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0004.rowP768L2392S0O0 p w inside
  · subst k
    have same : P768L2392S1O0.box = b := Option.some.inj (sourceP768L2392S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0004.rowP768L2392S1O0 p w inside
  · subst k
    have same : P768L2417S0O0.box = b := Option.some.inj (sourceP768L2417S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0004.rowP768L2417S0O0 p w inside
  · subst k
    have same : P768L2768S0O0.box = b := Option.some.inj (sourceP768L2768S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0004.rowP768L2768S0O0 p w inside
  · subst k
    have same : P768L2768S1O0.box = b := Option.some.inj (sourceP768L2768S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0004.rowP768L2768S1O0 p w inside
  · subst k
    have same : P768L2768S2O0.box = b := Option.some.inj (sourceP768L2768S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0004.rowP768L2768S2O0 p w inside
  · subst k
    have same : P768L2779S0O0.box = b := Option.some.inj (sourceP768L2779S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0004.rowP768L2779S0O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0004
