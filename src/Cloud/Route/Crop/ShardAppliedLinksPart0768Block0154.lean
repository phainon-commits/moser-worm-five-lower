import Cloud.Route.Crop.AppliedLinksPart0768Block0154
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0154
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,27697,33,0),P768L27697S33O0.box),((768,27697,36,0),P768L27697S36O0.box),((768,27697,37,0),P768L27697S37O0.box),((768,27697,38,0),P768L27697S38O0.box),((768,27704,0,0),P768L27704S0O0.box),((768,27704,1,0),P768L27704S1O0.box),((768,27704,2,0),P768L27704S2O0.box),((768,27704,5,0),P768L27704S5O0.box),((768,27704,7,0),P768L27704S7O0.box),((768,27704,8,0),P768L27704S8O0.box),((768,27704,9,0),P768L27704S9O0.box),((768,27704,10,0),P768L27704S10O0.box),((768,27704,13,0),P768L27704S13O0.box),((768,27704,14,0),P768L27704S14O0.box),((768,27704,15,0),P768L27704S15O0.box),((768,27704,17,0),P768L27704S17O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L27697S33O0 : source (768,27697,33,0) = some P768L27697S33O0.box := by decide +kernel
theorem sourceP768L27697S36O0 : source (768,27697,36,0) = some P768L27697S36O0.box := by decide +kernel
theorem sourceP768L27697S37O0 : source (768,27697,37,0) = some P768L27697S37O0.box := by decide +kernel
theorem sourceP768L27697S38O0 : source (768,27697,38,0) = some P768L27697S38O0.box := by decide +kernel
theorem sourceP768L27704S0O0 : source (768,27704,0,0) = some P768L27704S0O0.box := by decide +kernel
theorem sourceP768L27704S1O0 : source (768,27704,1,0) = some P768L27704S1O0.box := by decide +kernel
theorem sourceP768L27704S2O0 : source (768,27704,2,0) = some P768L27704S2O0.box := by decide +kernel
theorem sourceP768L27704S5O0 : source (768,27704,5,0) = some P768L27704S5O0.box := by decide +kernel
theorem sourceP768L27704S7O0 : source (768,27704,7,0) = some P768L27704S7O0.box := by decide +kernel
theorem sourceP768L27704S8O0 : source (768,27704,8,0) = some P768L27704S8O0.box := by decide +kernel
theorem sourceP768L27704S9O0 : source (768,27704,9,0) = some P768L27704S9O0.box := by decide +kernel
theorem sourceP768L27704S10O0 : source (768,27704,10,0) = some P768L27704S10O0.box := by decide +kernel
theorem sourceP768L27704S13O0 : source (768,27704,13,0) = some P768L27704S13O0.box := by decide +kernel
theorem sourceP768L27704S14O0 : source (768,27704,14,0) = some P768L27704S14O0.box := by decide +kernel
theorem sourceP768L27704S15O0 : source (768,27704,15,0) = some P768L27704S15O0.box := by decide +kernel
theorem sourceP768L27704S17O0 : source (768,27704,17,0) = some P768L27704S17O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,27697,33,0) ∨ k = (768,27697,36,0) ∨ k = (768,27697,37,0) ∨ k = (768,27697,38,0) ∨ k = (768,27704,0,0) ∨ k = (768,27704,1,0) ∨ k = (768,27704,2,0) ∨ k = (768,27704,5,0) ∨ k = (768,27704,7,0) ∨ k = (768,27704,8,0) ∨ k = (768,27704,9,0) ∨ k = (768,27704,10,0) ∨ k = (768,27704,13,0) ∨ k = (768,27704,14,0) ∨ k = (768,27704,15,0) ∨ k = (768,27704,17,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L27697S33O0.box = b := Option.some.inj (sourceP768L27697S33O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0154.rowP768L27697S33O0 p w inside
  · subst k
    have same : P768L27697S36O0.box = b := Option.some.inj (sourceP768L27697S36O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0154.rowP768L27697S36O0 p w inside
  · subst k
    have same : P768L27697S37O0.box = b := Option.some.inj (sourceP768L27697S37O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0154.rowP768L27697S37O0 p w inside
  · subst k
    have same : P768L27697S38O0.box = b := Option.some.inj (sourceP768L27697S38O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0154.rowP768L27697S38O0 p w inside
  · subst k
    have same : P768L27704S0O0.box = b := Option.some.inj (sourceP768L27704S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0154.rowP768L27704S0O0 p w inside
  · subst k
    have same : P768L27704S1O0.box = b := Option.some.inj (sourceP768L27704S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0154.rowP768L27704S1O0 p w inside
  · subst k
    have same : P768L27704S2O0.box = b := Option.some.inj (sourceP768L27704S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0154.rowP768L27704S2O0 p w inside
  · subst k
    have same : P768L27704S5O0.box = b := Option.some.inj (sourceP768L27704S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0154.rowP768L27704S5O0 p w inside
  · subst k
    have same : P768L27704S7O0.box = b := Option.some.inj (sourceP768L27704S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0154.rowP768L27704S7O0 p w inside
  · subst k
    have same : P768L27704S8O0.box = b := Option.some.inj (sourceP768L27704S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0154.rowP768L27704S8O0 p w inside
  · subst k
    have same : P768L27704S9O0.box = b := Option.some.inj (sourceP768L27704S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0154.rowP768L27704S9O0 p w inside
  · subst k
    have same : P768L27704S10O0.box = b := Option.some.inj (sourceP768L27704S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0154.rowP768L27704S10O0 p w inside
  · subst k
    have same : P768L27704S13O0.box = b := Option.some.inj (sourceP768L27704S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0154.rowP768L27704S13O0 p w inside
  · subst k
    have same : P768L27704S14O0.box = b := Option.some.inj (sourceP768L27704S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0154.rowP768L27704S14O0 p w inside
  · subst k
    have same : P768L27704S15O0.box = b := Option.some.inj (sourceP768L27704S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0154.rowP768L27704S15O0 p w inside
  · subst k
    have same : P768L27704S17O0.box = b := Option.some.inj (sourceP768L27704S17O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0154.rowP768L27704S17O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0154
