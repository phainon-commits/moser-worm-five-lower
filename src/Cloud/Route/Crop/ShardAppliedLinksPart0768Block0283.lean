import Cloud.Route.Crop.AppliedLinksPart0768Block0283
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0283
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,35466,14,0),P768L35466S14O0.box),((768,35467,5,0),P768L35467S5O0.box),((768,35469,0,0),P768L35469S0O0.box),((768,35469,1,0),P768L35469S1O0.box),((768,35471,15,0),P768L35471S15O0.box),((768,35479,0,0),P768L35479S0O0.box),((768,35522,6,0),P768L35522S6O0.box),((768,35527,0,0),P768L35527S0O0.box),((768,35527,4,0),P768L35527S4O0.box),((768,35527,8,0),P768L35527S8O0.box),((768,35527,11,0),P768L35527S11O0.box),((768,35527,14,0),P768L35527S14O0.box),((768,35528,0,0),P768L35528S0O0.box),((768,35528,1,0),P768L35528S1O0.box),((768,35528,2,0),P768L35528S2O0.box),((768,35528,7,0),P768L35528S7O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L35466S14O0 : source (768,35466,14,0) = some P768L35466S14O0.box := by decide +kernel
theorem sourceP768L35467S5O0 : source (768,35467,5,0) = some P768L35467S5O0.box := by decide +kernel
theorem sourceP768L35469S0O0 : source (768,35469,0,0) = some P768L35469S0O0.box := by decide +kernel
theorem sourceP768L35469S1O0 : source (768,35469,1,0) = some P768L35469S1O0.box := by decide +kernel
theorem sourceP768L35471S15O0 : source (768,35471,15,0) = some P768L35471S15O0.box := by decide +kernel
theorem sourceP768L35479S0O0 : source (768,35479,0,0) = some P768L35479S0O0.box := by decide +kernel
theorem sourceP768L35522S6O0 : source (768,35522,6,0) = some P768L35522S6O0.box := by decide +kernel
theorem sourceP768L35527S0O0 : source (768,35527,0,0) = some P768L35527S0O0.box := by decide +kernel
theorem sourceP768L35527S4O0 : source (768,35527,4,0) = some P768L35527S4O0.box := by decide +kernel
theorem sourceP768L35527S8O0 : source (768,35527,8,0) = some P768L35527S8O0.box := by decide +kernel
theorem sourceP768L35527S11O0 : source (768,35527,11,0) = some P768L35527S11O0.box := by decide +kernel
theorem sourceP768L35527S14O0 : source (768,35527,14,0) = some P768L35527S14O0.box := by decide +kernel
theorem sourceP768L35528S0O0 : source (768,35528,0,0) = some P768L35528S0O0.box := by decide +kernel
theorem sourceP768L35528S1O0 : source (768,35528,1,0) = some P768L35528S1O0.box := by decide +kernel
theorem sourceP768L35528S2O0 : source (768,35528,2,0) = some P768L35528S2O0.box := by decide +kernel
theorem sourceP768L35528S7O0 : source (768,35528,7,0) = some P768L35528S7O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,35466,14,0) ∨ k = (768,35467,5,0) ∨ k = (768,35469,0,0) ∨ k = (768,35469,1,0) ∨ k = (768,35471,15,0) ∨ k = (768,35479,0,0) ∨ k = (768,35522,6,0) ∨ k = (768,35527,0,0) ∨ k = (768,35527,4,0) ∨ k = (768,35527,8,0) ∨ k = (768,35527,11,0) ∨ k = (768,35527,14,0) ∨ k = (768,35528,0,0) ∨ k = (768,35528,1,0) ∨ k = (768,35528,2,0) ∨ k = (768,35528,7,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L35466S14O0.box = b := Option.some.inj (sourceP768L35466S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0283.rowP768L35466S14O0 p w inside
  · subst k
    have same : P768L35467S5O0.box = b := Option.some.inj (sourceP768L35467S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0283.rowP768L35467S5O0 p w inside
  · subst k
    have same : P768L35469S0O0.box = b := Option.some.inj (sourceP768L35469S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0283.rowP768L35469S0O0 p w inside
  · subst k
    have same : P768L35469S1O0.box = b := Option.some.inj (sourceP768L35469S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0283.rowP768L35469S1O0 p w inside
  · subst k
    have same : P768L35471S15O0.box = b := Option.some.inj (sourceP768L35471S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0283.rowP768L35471S15O0 p w inside
  · subst k
    have same : P768L35479S0O0.box = b := Option.some.inj (sourceP768L35479S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0283.rowP768L35479S0O0 p w inside
  · subst k
    have same : P768L35522S6O0.box = b := Option.some.inj (sourceP768L35522S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0283.rowP768L35522S6O0 p w inside
  · subst k
    have same : P768L35527S0O0.box = b := Option.some.inj (sourceP768L35527S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0283.rowP768L35527S0O0 p w inside
  · subst k
    have same : P768L35527S4O0.box = b := Option.some.inj (sourceP768L35527S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0283.rowP768L35527S4O0 p w inside
  · subst k
    have same : P768L35527S8O0.box = b := Option.some.inj (sourceP768L35527S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0283.rowP768L35527S8O0 p w inside
  · subst k
    have same : P768L35527S11O0.box = b := Option.some.inj (sourceP768L35527S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0283.rowP768L35527S11O0 p w inside
  · subst k
    have same : P768L35527S14O0.box = b := Option.some.inj (sourceP768L35527S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0283.rowP768L35527S14O0 p w inside
  · subst k
    have same : P768L35528S0O0.box = b := Option.some.inj (sourceP768L35528S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0283.rowP768L35528S0O0 p w inside
  · subst k
    have same : P768L35528S1O0.box = b := Option.some.inj (sourceP768L35528S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0283.rowP768L35528S1O0 p w inside
  · subst k
    have same : P768L35528S2O0.box = b := Option.some.inj (sourceP768L35528S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0283.rowP768L35528S2O0 p w inside
  · subst k
    have same : P768L35528S7O0.box = b := Option.some.inj (sourceP768L35528S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0283.rowP768L35528S7O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0283
