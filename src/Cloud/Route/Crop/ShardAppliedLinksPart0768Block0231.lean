import Cloud.Route.Crop.AppliedLinksPart0768Block0231
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0231
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,30504,16,0),P768L30504S16O0.box),((768,30504,17,0),P768L30504S17O0.box),((768,30504,18,0),P768L30504S18O0.box),((768,30505,1,0),P768L30505S1O0.box),((768,30509,4,0),P768L30509S4O0.box),((768,30509,5,0),P768L30509S5O0.box),((768,30509,6,0),P768L30509S6O0.box),((768,30509,7,0),P768L30509S7O0.box),((768,30509,19,0),P768L30509S19O0.box),((768,30509,20,0),P768L30509S20O0.box),((768,30509,21,0),P768L30509S21O0.box),((768,30509,22,0),P768L30509S22O0.box),((768,30514,2,0),P768L30514S2O0.box),((768,30521,2,0),P768L30521S2O0.box),((768,30525,0,0),P768L30525S0O0.box),((768,30525,7,0),P768L30525S7O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L30504S16O0 : source (768,30504,16,0) = some P768L30504S16O0.box := by decide +kernel
theorem sourceP768L30504S17O0 : source (768,30504,17,0) = some P768L30504S17O0.box := by decide +kernel
theorem sourceP768L30504S18O0 : source (768,30504,18,0) = some P768L30504S18O0.box := by decide +kernel
theorem sourceP768L30505S1O0 : source (768,30505,1,0) = some P768L30505S1O0.box := by decide +kernel
theorem sourceP768L30509S4O0 : source (768,30509,4,0) = some P768L30509S4O0.box := by decide +kernel
theorem sourceP768L30509S5O0 : source (768,30509,5,0) = some P768L30509S5O0.box := by decide +kernel
theorem sourceP768L30509S6O0 : source (768,30509,6,0) = some P768L30509S6O0.box := by decide +kernel
theorem sourceP768L30509S7O0 : source (768,30509,7,0) = some P768L30509S7O0.box := by decide +kernel
theorem sourceP768L30509S19O0 : source (768,30509,19,0) = some P768L30509S19O0.box := by decide +kernel
theorem sourceP768L30509S20O0 : source (768,30509,20,0) = some P768L30509S20O0.box := by decide +kernel
theorem sourceP768L30509S21O0 : source (768,30509,21,0) = some P768L30509S21O0.box := by decide +kernel
theorem sourceP768L30509S22O0 : source (768,30509,22,0) = some P768L30509S22O0.box := by decide +kernel
theorem sourceP768L30514S2O0 : source (768,30514,2,0) = some P768L30514S2O0.box := by decide +kernel
theorem sourceP768L30521S2O0 : source (768,30521,2,0) = some P768L30521S2O0.box := by decide +kernel
theorem sourceP768L30525S0O0 : source (768,30525,0,0) = some P768L30525S0O0.box := by decide +kernel
theorem sourceP768L30525S7O0 : source (768,30525,7,0) = some P768L30525S7O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,30504,16,0) ∨ k = (768,30504,17,0) ∨ k = (768,30504,18,0) ∨ k = (768,30505,1,0) ∨ k = (768,30509,4,0) ∨ k = (768,30509,5,0) ∨ k = (768,30509,6,0) ∨ k = (768,30509,7,0) ∨ k = (768,30509,19,0) ∨ k = (768,30509,20,0) ∨ k = (768,30509,21,0) ∨ k = (768,30509,22,0) ∨ k = (768,30514,2,0) ∨ k = (768,30521,2,0) ∨ k = (768,30525,0,0) ∨ k = (768,30525,7,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L30504S16O0.box = b := Option.some.inj (sourceP768L30504S16O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0231.rowP768L30504S16O0 p w inside
  · subst k
    have same : P768L30504S17O0.box = b := Option.some.inj (sourceP768L30504S17O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0231.rowP768L30504S17O0 p w inside
  · subst k
    have same : P768L30504S18O0.box = b := Option.some.inj (sourceP768L30504S18O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0231.rowP768L30504S18O0 p w inside
  · subst k
    have same : P768L30505S1O0.box = b := Option.some.inj (sourceP768L30505S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0231.rowP768L30505S1O0 p w inside
  · subst k
    have same : P768L30509S4O0.box = b := Option.some.inj (sourceP768L30509S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0231.rowP768L30509S4O0 p w inside
  · subst k
    have same : P768L30509S5O0.box = b := Option.some.inj (sourceP768L30509S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0231.rowP768L30509S5O0 p w inside
  · subst k
    have same : P768L30509S6O0.box = b := Option.some.inj (sourceP768L30509S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0231.rowP768L30509S6O0 p w inside
  · subst k
    have same : P768L30509S7O0.box = b := Option.some.inj (sourceP768L30509S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0231.rowP768L30509S7O0 p w inside
  · subst k
    have same : P768L30509S19O0.box = b := Option.some.inj (sourceP768L30509S19O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0231.rowP768L30509S19O0 p w inside
  · subst k
    have same : P768L30509S20O0.box = b := Option.some.inj (sourceP768L30509S20O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0231.rowP768L30509S20O0 p w inside
  · subst k
    have same : P768L30509S21O0.box = b := Option.some.inj (sourceP768L30509S21O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0231.rowP768L30509S21O0 p w inside
  · subst k
    have same : P768L30509S22O0.box = b := Option.some.inj (sourceP768L30509S22O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0231.rowP768L30509S22O0 p w inside
  · subst k
    have same : P768L30514S2O0.box = b := Option.some.inj (sourceP768L30514S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0231.rowP768L30514S2O0 p w inside
  · subst k
    have same : P768L30521S2O0.box = b := Option.some.inj (sourceP768L30521S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0231.rowP768L30521S2O0 p w inside
  · subst k
    have same : P768L30525S0O0.box = b := Option.some.inj (sourceP768L30525S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0231.rowP768L30525S0O0 p w inside
  · subst k
    have same : P768L30525S7O0.box = b := Option.some.inj (sourceP768L30525S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0231.rowP768L30525S7O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0231
