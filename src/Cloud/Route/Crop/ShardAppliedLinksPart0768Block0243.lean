import Cloud.Route.Crop.AppliedLinksPart0768Block0243
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0243
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,32372,6,0),P768L32372S6O0.box),((768,32372,7,0),P768L32372S7O0.box),((768,32385,0,0),P768L32385S0O0.box),((768,32385,1,0),P768L32385S1O0.box),((768,32655,0,0),P768L32655S0O0.box),((768,32655,1,0),P768L32655S1O0.box),((768,32669,0,0),P768L32669S0O0.box),((768,32723,0,0),P768L32723S0O0.box),((768,32723,1,0),P768L32723S1O0.box),((768,32723,2,0),P768L32723S2O0.box),((768,32758,0,0),P768L32758S0O0.box),((768,32758,1,0),P768L32758S1O0.box),((768,33144,1,0),P768L33144S1O0.box),((768,33296,0,0),P768L33296S0O0.box),((768,33392,0,0),P768L33392S0O0.box),((768,33392,1,0),P768L33392S1O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L32372S6O0 : source (768,32372,6,0) = some P768L32372S6O0.box := by decide +kernel
theorem sourceP768L32372S7O0 : source (768,32372,7,0) = some P768L32372S7O0.box := by decide +kernel
theorem sourceP768L32385S0O0 : source (768,32385,0,0) = some P768L32385S0O0.box := by decide +kernel
theorem sourceP768L32385S1O0 : source (768,32385,1,0) = some P768L32385S1O0.box := by decide +kernel
theorem sourceP768L32655S0O0 : source (768,32655,0,0) = some P768L32655S0O0.box := by decide +kernel
theorem sourceP768L32655S1O0 : source (768,32655,1,0) = some P768L32655S1O0.box := by decide +kernel
theorem sourceP768L32669S0O0 : source (768,32669,0,0) = some P768L32669S0O0.box := by decide +kernel
theorem sourceP768L32723S0O0 : source (768,32723,0,0) = some P768L32723S0O0.box := by decide +kernel
theorem sourceP768L32723S1O0 : source (768,32723,1,0) = some P768L32723S1O0.box := by decide +kernel
theorem sourceP768L32723S2O0 : source (768,32723,2,0) = some P768L32723S2O0.box := by decide +kernel
theorem sourceP768L32758S0O0 : source (768,32758,0,0) = some P768L32758S0O0.box := by decide +kernel
theorem sourceP768L32758S1O0 : source (768,32758,1,0) = some P768L32758S1O0.box := by decide +kernel
theorem sourceP768L33144S1O0 : source (768,33144,1,0) = some P768L33144S1O0.box := by decide +kernel
theorem sourceP768L33296S0O0 : source (768,33296,0,0) = some P768L33296S0O0.box := by decide +kernel
theorem sourceP768L33392S0O0 : source (768,33392,0,0) = some P768L33392S0O0.box := by decide +kernel
theorem sourceP768L33392S1O0 : source (768,33392,1,0) = some P768L33392S1O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,32372,6,0) ∨ k = (768,32372,7,0) ∨ k = (768,32385,0,0) ∨ k = (768,32385,1,0) ∨ k = (768,32655,0,0) ∨ k = (768,32655,1,0) ∨ k = (768,32669,0,0) ∨ k = (768,32723,0,0) ∨ k = (768,32723,1,0) ∨ k = (768,32723,2,0) ∨ k = (768,32758,0,0) ∨ k = (768,32758,1,0) ∨ k = (768,33144,1,0) ∨ k = (768,33296,0,0) ∨ k = (768,33392,0,0) ∨ k = (768,33392,1,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L32372S6O0.box = b := Option.some.inj (sourceP768L32372S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0243.rowP768L32372S6O0 p w inside
  · subst k
    have same : P768L32372S7O0.box = b := Option.some.inj (sourceP768L32372S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0243.rowP768L32372S7O0 p w inside
  · subst k
    have same : P768L32385S0O0.box = b := Option.some.inj (sourceP768L32385S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0243.rowP768L32385S0O0 p w inside
  · subst k
    have same : P768L32385S1O0.box = b := Option.some.inj (sourceP768L32385S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0243.rowP768L32385S1O0 p w inside
  · subst k
    have same : P768L32655S0O0.box = b := Option.some.inj (sourceP768L32655S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0243.rowP768L32655S0O0 p w inside
  · subst k
    have same : P768L32655S1O0.box = b := Option.some.inj (sourceP768L32655S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0243.rowP768L32655S1O0 p w inside
  · subst k
    have same : P768L32669S0O0.box = b := Option.some.inj (sourceP768L32669S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0243.rowP768L32669S0O0 p w inside
  · subst k
    have same : P768L32723S0O0.box = b := Option.some.inj (sourceP768L32723S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0243.rowP768L32723S0O0 p w inside
  · subst k
    have same : P768L32723S1O0.box = b := Option.some.inj (sourceP768L32723S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0243.rowP768L32723S1O0 p w inside
  · subst k
    have same : P768L32723S2O0.box = b := Option.some.inj (sourceP768L32723S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0243.rowP768L32723S2O0 p w inside
  · subst k
    have same : P768L32758S0O0.box = b := Option.some.inj (sourceP768L32758S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0243.rowP768L32758S0O0 p w inside
  · subst k
    have same : P768L32758S1O0.box = b := Option.some.inj (sourceP768L32758S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0243.rowP768L32758S1O0 p w inside
  · subst k
    have same : P768L33144S1O0.box = b := Option.some.inj (sourceP768L33144S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0243.rowP768L33144S1O0 p w inside
  · subst k
    have same : P768L33296S0O0.box = b := Option.some.inj (sourceP768L33296S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0243.rowP768L33296S0O0 p w inside
  · subst k
    have same : P768L33392S0O0.box = b := Option.some.inj (sourceP768L33392S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0243.rowP768L33392S0O0 p w inside
  · subst k
    have same : P768L33392S1O0.box = b := Option.some.inj (sourceP768L33392S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0243.rowP768L33392S1O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0243
