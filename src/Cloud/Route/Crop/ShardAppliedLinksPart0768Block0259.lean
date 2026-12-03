import Cloud.Route.Crop.AppliedLinksPart0768Block0259
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0259
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,34711,5,0),P768L34711S5O0.box),((768,34711,6,0),P768L34711S6O0.box),((768,34711,15,0),P768L34711S15O0.box),((768,34711,16,0),P768L34711S16O0.box),((768,34715,4,0),P768L34715S4O0.box),((768,34718,0,0),P768L34718S0O0.box),((768,34718,1,0),P768L34718S1O0.box),((768,34719,0,0),P768L34719S0O0.box),((768,34719,2,0),P768L34719S2O0.box),((768,34720,0,0),P768L34720S0O0.box),((768,34723,6,0),P768L34723S6O0.box),((768,34723,7,0),P768L34723S7O0.box),((768,34723,18,0),P768L34723S18O0.box),((768,34723,19,0),P768L34723S19O0.box),((768,34746,0,0),P768L34746S0O0.box),((768,34746,1,0),P768L34746S1O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L34711S5O0 : source (768,34711,5,0) = some P768L34711S5O0.box := by decide +kernel
theorem sourceP768L34711S6O0 : source (768,34711,6,0) = some P768L34711S6O0.box := by decide +kernel
theorem sourceP768L34711S15O0 : source (768,34711,15,0) = some P768L34711S15O0.box := by decide +kernel
theorem sourceP768L34711S16O0 : source (768,34711,16,0) = some P768L34711S16O0.box := by decide +kernel
theorem sourceP768L34715S4O0 : source (768,34715,4,0) = some P768L34715S4O0.box := by decide +kernel
theorem sourceP768L34718S0O0 : source (768,34718,0,0) = some P768L34718S0O0.box := by decide +kernel
theorem sourceP768L34718S1O0 : source (768,34718,1,0) = some P768L34718S1O0.box := by decide +kernel
theorem sourceP768L34719S0O0 : source (768,34719,0,0) = some P768L34719S0O0.box := by decide +kernel
theorem sourceP768L34719S2O0 : source (768,34719,2,0) = some P768L34719S2O0.box := by decide +kernel
theorem sourceP768L34720S0O0 : source (768,34720,0,0) = some P768L34720S0O0.box := by decide +kernel
theorem sourceP768L34723S6O0 : source (768,34723,6,0) = some P768L34723S6O0.box := by decide +kernel
theorem sourceP768L34723S7O0 : source (768,34723,7,0) = some P768L34723S7O0.box := by decide +kernel
theorem sourceP768L34723S18O0 : source (768,34723,18,0) = some P768L34723S18O0.box := by decide +kernel
theorem sourceP768L34723S19O0 : source (768,34723,19,0) = some P768L34723S19O0.box := by decide +kernel
theorem sourceP768L34746S0O0 : source (768,34746,0,0) = some P768L34746S0O0.box := by decide +kernel
theorem sourceP768L34746S1O0 : source (768,34746,1,0) = some P768L34746S1O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,34711,5,0) ∨ k = (768,34711,6,0) ∨ k = (768,34711,15,0) ∨ k = (768,34711,16,0) ∨ k = (768,34715,4,0) ∨ k = (768,34718,0,0) ∨ k = (768,34718,1,0) ∨ k = (768,34719,0,0) ∨ k = (768,34719,2,0) ∨ k = (768,34720,0,0) ∨ k = (768,34723,6,0) ∨ k = (768,34723,7,0) ∨ k = (768,34723,18,0) ∨ k = (768,34723,19,0) ∨ k = (768,34746,0,0) ∨ k = (768,34746,1,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L34711S5O0.box = b := Option.some.inj (sourceP768L34711S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0259.rowP768L34711S5O0 p w inside
  · subst k
    have same : P768L34711S6O0.box = b := Option.some.inj (sourceP768L34711S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0259.rowP768L34711S6O0 p w inside
  · subst k
    have same : P768L34711S15O0.box = b := Option.some.inj (sourceP768L34711S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0259.rowP768L34711S15O0 p w inside
  · subst k
    have same : P768L34711S16O0.box = b := Option.some.inj (sourceP768L34711S16O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0259.rowP768L34711S16O0 p w inside
  · subst k
    have same : P768L34715S4O0.box = b := Option.some.inj (sourceP768L34715S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0259.rowP768L34715S4O0 p w inside
  · subst k
    have same : P768L34718S0O0.box = b := Option.some.inj (sourceP768L34718S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0259.rowP768L34718S0O0 p w inside
  · subst k
    have same : P768L34718S1O0.box = b := Option.some.inj (sourceP768L34718S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0259.rowP768L34718S1O0 p w inside
  · subst k
    have same : P768L34719S0O0.box = b := Option.some.inj (sourceP768L34719S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0259.rowP768L34719S0O0 p w inside
  · subst k
    have same : P768L34719S2O0.box = b := Option.some.inj (sourceP768L34719S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0259.rowP768L34719S2O0 p w inside
  · subst k
    have same : P768L34720S0O0.box = b := Option.some.inj (sourceP768L34720S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0259.rowP768L34720S0O0 p w inside
  · subst k
    have same : P768L34723S6O0.box = b := Option.some.inj (sourceP768L34723S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0259.rowP768L34723S6O0 p w inside
  · subst k
    have same : P768L34723S7O0.box = b := Option.some.inj (sourceP768L34723S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0259.rowP768L34723S7O0 p w inside
  · subst k
    have same : P768L34723S18O0.box = b := Option.some.inj (sourceP768L34723S18O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0259.rowP768L34723S18O0 p w inside
  · subst k
    have same : P768L34723S19O0.box = b := Option.some.inj (sourceP768L34723S19O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0259.rowP768L34723S19O0 p w inside
  · subst k
    have same : P768L34746S0O0.box = b := Option.some.inj (sourceP768L34746S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0259.rowP768L34746S0O0 p w inside
  · subst k
    have same : P768L34746S1O0.box = b := Option.some.inj (sourceP768L34746S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0259.rowP768L34746S1O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0259
