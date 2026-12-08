import Cloud.Route.Crop.AppliedLinksPart0768Block0021
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0021
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,14901,9,0),P768L14901S9O0.box),((768,14901,10,0),P768L14901S10O0.box),((768,14901,11,0),P768L14901S11O0.box),((768,14901,12,0),P768L14901S12O0.box),((768,14901,13,0),P768L14901S13O0.box),((768,14901,14,0),P768L14901S14O0.box),((768,14901,15,0),P768L14901S15O0.box),((768,14901,16,0),P768L14901S16O0.box),((768,14908,0,0),P768L14908S0O0.box),((768,14908,1,0),P768L14908S1O0.box),((768,14908,2,0),P768L14908S2O0.box),((768,14925,0,0),P768L14925S0O0.box),((768,14925,1,0),P768L14925S1O0.box),((768,14925,2,0),P768L14925S2O0.box),((768,14949,1,0),P768L14949S1O0.box),((768,14962,1,0),P768L14962S1O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L14901S9O0 : source (768,14901,9,0) = some P768L14901S9O0.box := by decide +kernel
theorem sourceP768L14901S10O0 : source (768,14901,10,0) = some P768L14901S10O0.box := by decide +kernel
theorem sourceP768L14901S11O0 : source (768,14901,11,0) = some P768L14901S11O0.box := by decide +kernel
theorem sourceP768L14901S12O0 : source (768,14901,12,0) = some P768L14901S12O0.box := by decide +kernel
theorem sourceP768L14901S13O0 : source (768,14901,13,0) = some P768L14901S13O0.box := by decide +kernel
theorem sourceP768L14901S14O0 : source (768,14901,14,0) = some P768L14901S14O0.box := by decide +kernel
theorem sourceP768L14901S15O0 : source (768,14901,15,0) = some P768L14901S15O0.box := by decide +kernel
theorem sourceP768L14901S16O0 : source (768,14901,16,0) = some P768L14901S16O0.box := by decide +kernel
theorem sourceP768L14908S0O0 : source (768,14908,0,0) = some P768L14908S0O0.box := by decide +kernel
theorem sourceP768L14908S1O0 : source (768,14908,1,0) = some P768L14908S1O0.box := by decide +kernel
theorem sourceP768L14908S2O0 : source (768,14908,2,0) = some P768L14908S2O0.box := by decide +kernel
theorem sourceP768L14925S0O0 : source (768,14925,0,0) = some P768L14925S0O0.box := by decide +kernel
theorem sourceP768L14925S1O0 : source (768,14925,1,0) = some P768L14925S1O0.box := by decide +kernel
theorem sourceP768L14925S2O0 : source (768,14925,2,0) = some P768L14925S2O0.box := by decide +kernel
theorem sourceP768L14949S1O0 : source (768,14949,1,0) = some P768L14949S1O0.box := by decide +kernel
theorem sourceP768L14962S1O0 : source (768,14962,1,0) = some P768L14962S1O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,14901,9,0) ∨ k = (768,14901,10,0) ∨ k = (768,14901,11,0) ∨ k = (768,14901,12,0) ∨ k = (768,14901,13,0) ∨ k = (768,14901,14,0) ∨ k = (768,14901,15,0) ∨ k = (768,14901,16,0) ∨ k = (768,14908,0,0) ∨ k = (768,14908,1,0) ∨ k = (768,14908,2,0) ∨ k = (768,14925,0,0) ∨ k = (768,14925,1,0) ∨ k = (768,14925,2,0) ∨ k = (768,14949,1,0) ∨ k = (768,14962,1,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L14901S9O0.box = b := Option.some.inj (sourceP768L14901S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0021.rowP768L14901S9O0 p w inside
  · subst k
    have same : P768L14901S10O0.box = b := Option.some.inj (sourceP768L14901S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0021.rowP768L14901S10O0 p w inside
  · subst k
    have same : P768L14901S11O0.box = b := Option.some.inj (sourceP768L14901S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0021.rowP768L14901S11O0 p w inside
  · subst k
    have same : P768L14901S12O0.box = b := Option.some.inj (sourceP768L14901S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0021.rowP768L14901S12O0 p w inside
  · subst k
    have same : P768L14901S13O0.box = b := Option.some.inj (sourceP768L14901S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0021.rowP768L14901S13O0 p w inside
  · subst k
    have same : P768L14901S14O0.box = b := Option.some.inj (sourceP768L14901S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0021.rowP768L14901S14O0 p w inside
  · subst k
    have same : P768L14901S15O0.box = b := Option.some.inj (sourceP768L14901S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0021.rowP768L14901S15O0 p w inside
  · subst k
    have same : P768L14901S16O0.box = b := Option.some.inj (sourceP768L14901S16O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0021.rowP768L14901S16O0 p w inside
  · subst k
    have same : P768L14908S0O0.box = b := Option.some.inj (sourceP768L14908S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0021.rowP768L14908S0O0 p w inside
  · subst k
    have same : P768L14908S1O0.box = b := Option.some.inj (sourceP768L14908S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0021.rowP768L14908S1O0 p w inside
  · subst k
    have same : P768L14908S2O0.box = b := Option.some.inj (sourceP768L14908S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0021.rowP768L14908S2O0 p w inside
  · subst k
    have same : P768L14925S0O0.box = b := Option.some.inj (sourceP768L14925S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0021.rowP768L14925S0O0 p w inside
  · subst k
    have same : P768L14925S1O0.box = b := Option.some.inj (sourceP768L14925S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0021.rowP768L14925S1O0 p w inside
  · subst k
    have same : P768L14925S2O0.box = b := Option.some.inj (sourceP768L14925S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0021.rowP768L14925S2O0 p w inside
  · subst k
    have same : P768L14949S1O0.box = b := Option.some.inj (sourceP768L14949S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0021.rowP768L14949S1O0 p w inside
  · subst k
    have same : P768L14962S1O0.box = b := Option.some.inj (sourceP768L14962S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0021.rowP768L14962S1O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0021
