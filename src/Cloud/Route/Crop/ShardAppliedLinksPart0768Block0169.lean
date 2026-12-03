import Cloud.Route.Crop.AppliedLinksPart0768Block0169
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0169
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,28439,10,0),P768L28439S10O0.box),((768,28439,11,0),P768L28439S11O0.box),((768,28439,12,0),P768L28439S12O0.box),((768,28440,8,0),P768L28440S8O0.box),((768,28440,9,0),P768L28440S9O0.box),((768,28440,11,0),P768L28440S11O0.box),((768,28440,14,0),P768L28440S14O0.box),((768,28442,4,0),P768L28442S4O0.box),((768,28442,11,0),P768L28442S11O0.box),((768,28442,12,0),P768L28442S12O0.box),((768,28444,4,0),P768L28444S4O0.box),((768,28445,4,0),P768L28445S4O0.box),((768,28447,1,0),P768L28447S1O0.box),((768,28447,5,0),P768L28447S5O0.box),((768,28447,6,0),P768L28447S6O0.box),((768,28447,7,0),P768L28447S7O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L28439S10O0 : source (768,28439,10,0) = some P768L28439S10O0.box := by decide +kernel
theorem sourceP768L28439S11O0 : source (768,28439,11,0) = some P768L28439S11O0.box := by decide +kernel
theorem sourceP768L28439S12O0 : source (768,28439,12,0) = some P768L28439S12O0.box := by decide +kernel
theorem sourceP768L28440S8O0 : source (768,28440,8,0) = some P768L28440S8O0.box := by decide +kernel
theorem sourceP768L28440S9O0 : source (768,28440,9,0) = some P768L28440S9O0.box := by decide +kernel
theorem sourceP768L28440S11O0 : source (768,28440,11,0) = some P768L28440S11O0.box := by decide +kernel
theorem sourceP768L28440S14O0 : source (768,28440,14,0) = some P768L28440S14O0.box := by decide +kernel
theorem sourceP768L28442S4O0 : source (768,28442,4,0) = some P768L28442S4O0.box := by decide +kernel
theorem sourceP768L28442S11O0 : source (768,28442,11,0) = some P768L28442S11O0.box := by decide +kernel
theorem sourceP768L28442S12O0 : source (768,28442,12,0) = some P768L28442S12O0.box := by decide +kernel
theorem sourceP768L28444S4O0 : source (768,28444,4,0) = some P768L28444S4O0.box := by decide +kernel
theorem sourceP768L28445S4O0 : source (768,28445,4,0) = some P768L28445S4O0.box := by decide +kernel
theorem sourceP768L28447S1O0 : source (768,28447,1,0) = some P768L28447S1O0.box := by decide +kernel
theorem sourceP768L28447S5O0 : source (768,28447,5,0) = some P768L28447S5O0.box := by decide +kernel
theorem sourceP768L28447S6O0 : source (768,28447,6,0) = some P768L28447S6O0.box := by decide +kernel
theorem sourceP768L28447S7O0 : source (768,28447,7,0) = some P768L28447S7O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,28439,10,0) ∨ k = (768,28439,11,0) ∨ k = (768,28439,12,0) ∨ k = (768,28440,8,0) ∨ k = (768,28440,9,0) ∨ k = (768,28440,11,0) ∨ k = (768,28440,14,0) ∨ k = (768,28442,4,0) ∨ k = (768,28442,11,0) ∨ k = (768,28442,12,0) ∨ k = (768,28444,4,0) ∨ k = (768,28445,4,0) ∨ k = (768,28447,1,0) ∨ k = (768,28447,5,0) ∨ k = (768,28447,6,0) ∨ k = (768,28447,7,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L28439S10O0.box = b := Option.some.inj (sourceP768L28439S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0169.rowP768L28439S10O0 p w inside
  · subst k
    have same : P768L28439S11O0.box = b := Option.some.inj (sourceP768L28439S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0169.rowP768L28439S11O0 p w inside
  · subst k
    have same : P768L28439S12O0.box = b := Option.some.inj (sourceP768L28439S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0169.rowP768L28439S12O0 p w inside
  · subst k
    have same : P768L28440S8O0.box = b := Option.some.inj (sourceP768L28440S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0169.rowP768L28440S8O0 p w inside
  · subst k
    have same : P768L28440S9O0.box = b := Option.some.inj (sourceP768L28440S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0169.rowP768L28440S9O0 p w inside
  · subst k
    have same : P768L28440S11O0.box = b := Option.some.inj (sourceP768L28440S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0169.rowP768L28440S11O0 p w inside
  · subst k
    have same : P768L28440S14O0.box = b := Option.some.inj (sourceP768L28440S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0169.rowP768L28440S14O0 p w inside
  · subst k
    have same : P768L28442S4O0.box = b := Option.some.inj (sourceP768L28442S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0169.rowP768L28442S4O0 p w inside
  · subst k
    have same : P768L28442S11O0.box = b := Option.some.inj (sourceP768L28442S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0169.rowP768L28442S11O0 p w inside
  · subst k
    have same : P768L28442S12O0.box = b := Option.some.inj (sourceP768L28442S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0169.rowP768L28442S12O0 p w inside
  · subst k
    have same : P768L28444S4O0.box = b := Option.some.inj (sourceP768L28444S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0169.rowP768L28444S4O0 p w inside
  · subst k
    have same : P768L28445S4O0.box = b := Option.some.inj (sourceP768L28445S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0169.rowP768L28445S4O0 p w inside
  · subst k
    have same : P768L28447S1O0.box = b := Option.some.inj (sourceP768L28447S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0169.rowP768L28447S1O0 p w inside
  · subst k
    have same : P768L28447S5O0.box = b := Option.some.inj (sourceP768L28447S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0169.rowP768L28447S5O0 p w inside
  · subst k
    have same : P768L28447S6O0.box = b := Option.some.inj (sourceP768L28447S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0169.rowP768L28447S6O0 p w inside
  · subst k
    have same : P768L28447S7O0.box = b := Option.some.inj (sourceP768L28447S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0169.rowP768L28447S7O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0169
