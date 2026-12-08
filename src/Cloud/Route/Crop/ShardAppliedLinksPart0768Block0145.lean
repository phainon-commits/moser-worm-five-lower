import Cloud.Route.Crop.AppliedLinksPart0768Block0145
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0145
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,27671,37,0),P768L27671S37O0.box),((768,27671,38,0),P768L27671S38O0.box),((768,27673,1,0),P768L27673S1O0.box),((768,27673,2,0),P768L27673S2O0.box),((768,27673,4,0),P768L27673S4O0.box),((768,27673,5,0),P768L27673S5O0.box),((768,27673,6,0),P768L27673S6O0.box),((768,27673,7,0),P768L27673S7O0.box),((768,27673,10,0),P768L27673S10O0.box),((768,27673,11,0),P768L27673S11O0.box),((768,27673,13,0),P768L27673S13O0.box),((768,27673,14,0),P768L27673S14O0.box),((768,27673,15,0),P768L27673S15O0.box),((768,27673,20,0),P768L27673S20O0.box),((768,27673,21,0),P768L27673S21O0.box),((768,27673,22,0),P768L27673S22O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L27671S37O0 : source (768,27671,37,0) = some P768L27671S37O0.box := by decide +kernel
theorem sourceP768L27671S38O0 : source (768,27671,38,0) = some P768L27671S38O0.box := by decide +kernel
theorem sourceP768L27673S1O0 : source (768,27673,1,0) = some P768L27673S1O0.box := by decide +kernel
theorem sourceP768L27673S2O0 : source (768,27673,2,0) = some P768L27673S2O0.box := by decide +kernel
theorem sourceP768L27673S4O0 : source (768,27673,4,0) = some P768L27673S4O0.box := by decide +kernel
theorem sourceP768L27673S5O0 : source (768,27673,5,0) = some P768L27673S5O0.box := by decide +kernel
theorem sourceP768L27673S6O0 : source (768,27673,6,0) = some P768L27673S6O0.box := by decide +kernel
theorem sourceP768L27673S7O0 : source (768,27673,7,0) = some P768L27673S7O0.box := by decide +kernel
theorem sourceP768L27673S10O0 : source (768,27673,10,0) = some P768L27673S10O0.box := by decide +kernel
theorem sourceP768L27673S11O0 : source (768,27673,11,0) = some P768L27673S11O0.box := by decide +kernel
theorem sourceP768L27673S13O0 : source (768,27673,13,0) = some P768L27673S13O0.box := by decide +kernel
theorem sourceP768L27673S14O0 : source (768,27673,14,0) = some P768L27673S14O0.box := by decide +kernel
theorem sourceP768L27673S15O0 : source (768,27673,15,0) = some P768L27673S15O0.box := by decide +kernel
theorem sourceP768L27673S20O0 : source (768,27673,20,0) = some P768L27673S20O0.box := by decide +kernel
theorem sourceP768L27673S21O0 : source (768,27673,21,0) = some P768L27673S21O0.box := by decide +kernel
theorem sourceP768L27673S22O0 : source (768,27673,22,0) = some P768L27673S22O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,27671,37,0) ∨ k = (768,27671,38,0) ∨ k = (768,27673,1,0) ∨ k = (768,27673,2,0) ∨ k = (768,27673,4,0) ∨ k = (768,27673,5,0) ∨ k = (768,27673,6,0) ∨ k = (768,27673,7,0) ∨ k = (768,27673,10,0) ∨ k = (768,27673,11,0) ∨ k = (768,27673,13,0) ∨ k = (768,27673,14,0) ∨ k = (768,27673,15,0) ∨ k = (768,27673,20,0) ∨ k = (768,27673,21,0) ∨ k = (768,27673,22,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L27671S37O0.box = b := Option.some.inj (sourceP768L27671S37O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0145.rowP768L27671S37O0 p w inside
  · subst k
    have same : P768L27671S38O0.box = b := Option.some.inj (sourceP768L27671S38O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0145.rowP768L27671S38O0 p w inside
  · subst k
    have same : P768L27673S1O0.box = b := Option.some.inj (sourceP768L27673S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0145.rowP768L27673S1O0 p w inside
  · subst k
    have same : P768L27673S2O0.box = b := Option.some.inj (sourceP768L27673S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0145.rowP768L27673S2O0 p w inside
  · subst k
    have same : P768L27673S4O0.box = b := Option.some.inj (sourceP768L27673S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0145.rowP768L27673S4O0 p w inside
  · subst k
    have same : P768L27673S5O0.box = b := Option.some.inj (sourceP768L27673S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0145.rowP768L27673S5O0 p w inside
  · subst k
    have same : P768L27673S6O0.box = b := Option.some.inj (sourceP768L27673S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0145.rowP768L27673S6O0 p w inside
  · subst k
    have same : P768L27673S7O0.box = b := Option.some.inj (sourceP768L27673S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0145.rowP768L27673S7O0 p w inside
  · subst k
    have same : P768L27673S10O0.box = b := Option.some.inj (sourceP768L27673S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0145.rowP768L27673S10O0 p w inside
  · subst k
    have same : P768L27673S11O0.box = b := Option.some.inj (sourceP768L27673S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0145.rowP768L27673S11O0 p w inside
  · subst k
    have same : P768L27673S13O0.box = b := Option.some.inj (sourceP768L27673S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0145.rowP768L27673S13O0 p w inside
  · subst k
    have same : P768L27673S14O0.box = b := Option.some.inj (sourceP768L27673S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0145.rowP768L27673S14O0 p w inside
  · subst k
    have same : P768L27673S15O0.box = b := Option.some.inj (sourceP768L27673S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0145.rowP768L27673S15O0 p w inside
  · subst k
    have same : P768L27673S20O0.box = b := Option.some.inj (sourceP768L27673S20O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0145.rowP768L27673S20O0 p w inside
  · subst k
    have same : P768L27673S21O0.box = b := Option.some.inj (sourceP768L27673S21O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0145.rowP768L27673S21O0 p w inside
  · subst k
    have same : P768L27673S22O0.box = b := Option.some.inj (sourceP768L27673S22O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0145.rowP768L27673S22O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0145
