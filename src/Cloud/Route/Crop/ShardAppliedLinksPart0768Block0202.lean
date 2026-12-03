import Cloud.Route.Crop.AppliedLinksPart0768Block0202
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0202
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,29743,14,0),P768L29743S14O0.box),((768,29743,18,0),P768L29743S18O0.box),((768,29743,22,0),P768L29743S22O0.box),((768,29743,25,0),P768L29743S25O0.box),((768,29743,27,0),P768L29743S27O0.box),((768,29743,28,0),P768L29743S28O0.box),((768,29743,31,0),P768L29743S31O0.box),((768,29744,10,0),P768L29744S10O0.box),((768,29744,11,0),P768L29744S11O0.box),((768,29744,14,0),P768L29744S14O0.box),((768,29748,2,0),P768L29748S2O0.box),((768,29748,12,0),P768L29748S12O0.box),((768,29748,15,0),P768L29748S15O0.box),((768,29748,16,0),P768L29748S16O0.box),((768,29754,2,0),P768L29754S2O0.box),((768,29754,12,0),P768L29754S12O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L29743S14O0 : source (768,29743,14,0) = some P768L29743S14O0.box := by decide +kernel
theorem sourceP768L29743S18O0 : source (768,29743,18,0) = some P768L29743S18O0.box := by decide +kernel
theorem sourceP768L29743S22O0 : source (768,29743,22,0) = some P768L29743S22O0.box := by decide +kernel
theorem sourceP768L29743S25O0 : source (768,29743,25,0) = some P768L29743S25O0.box := by decide +kernel
theorem sourceP768L29743S27O0 : source (768,29743,27,0) = some P768L29743S27O0.box := by decide +kernel
theorem sourceP768L29743S28O0 : source (768,29743,28,0) = some P768L29743S28O0.box := by decide +kernel
theorem sourceP768L29743S31O0 : source (768,29743,31,0) = some P768L29743S31O0.box := by decide +kernel
theorem sourceP768L29744S10O0 : source (768,29744,10,0) = some P768L29744S10O0.box := by decide +kernel
theorem sourceP768L29744S11O0 : source (768,29744,11,0) = some P768L29744S11O0.box := by decide +kernel
theorem sourceP768L29744S14O0 : source (768,29744,14,0) = some P768L29744S14O0.box := by decide +kernel
theorem sourceP768L29748S2O0 : source (768,29748,2,0) = some P768L29748S2O0.box := by decide +kernel
theorem sourceP768L29748S12O0 : source (768,29748,12,0) = some P768L29748S12O0.box := by decide +kernel
theorem sourceP768L29748S15O0 : source (768,29748,15,0) = some P768L29748S15O0.box := by decide +kernel
theorem sourceP768L29748S16O0 : source (768,29748,16,0) = some P768L29748S16O0.box := by decide +kernel
theorem sourceP768L29754S2O0 : source (768,29754,2,0) = some P768L29754S2O0.box := by decide +kernel
theorem sourceP768L29754S12O0 : source (768,29754,12,0) = some P768L29754S12O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,29743,14,0) ∨ k = (768,29743,18,0) ∨ k = (768,29743,22,0) ∨ k = (768,29743,25,0) ∨ k = (768,29743,27,0) ∨ k = (768,29743,28,0) ∨ k = (768,29743,31,0) ∨ k = (768,29744,10,0) ∨ k = (768,29744,11,0) ∨ k = (768,29744,14,0) ∨ k = (768,29748,2,0) ∨ k = (768,29748,12,0) ∨ k = (768,29748,15,0) ∨ k = (768,29748,16,0) ∨ k = (768,29754,2,0) ∨ k = (768,29754,12,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L29743S14O0.box = b := Option.some.inj (sourceP768L29743S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0202.rowP768L29743S14O0 p w inside
  · subst k
    have same : P768L29743S18O0.box = b := Option.some.inj (sourceP768L29743S18O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0202.rowP768L29743S18O0 p w inside
  · subst k
    have same : P768L29743S22O0.box = b := Option.some.inj (sourceP768L29743S22O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0202.rowP768L29743S22O0 p w inside
  · subst k
    have same : P768L29743S25O0.box = b := Option.some.inj (sourceP768L29743S25O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0202.rowP768L29743S25O0 p w inside
  · subst k
    have same : P768L29743S27O0.box = b := Option.some.inj (sourceP768L29743S27O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0202.rowP768L29743S27O0 p w inside
  · subst k
    have same : P768L29743S28O0.box = b := Option.some.inj (sourceP768L29743S28O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0202.rowP768L29743S28O0 p w inside
  · subst k
    have same : P768L29743S31O0.box = b := Option.some.inj (sourceP768L29743S31O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0202.rowP768L29743S31O0 p w inside
  · subst k
    have same : P768L29744S10O0.box = b := Option.some.inj (sourceP768L29744S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0202.rowP768L29744S10O0 p w inside
  · subst k
    have same : P768L29744S11O0.box = b := Option.some.inj (sourceP768L29744S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0202.rowP768L29744S11O0 p w inside
  · subst k
    have same : P768L29744S14O0.box = b := Option.some.inj (sourceP768L29744S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0202.rowP768L29744S14O0 p w inside
  · subst k
    have same : P768L29748S2O0.box = b := Option.some.inj (sourceP768L29748S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0202.rowP768L29748S2O0 p w inside
  · subst k
    have same : P768L29748S12O0.box = b := Option.some.inj (sourceP768L29748S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0202.rowP768L29748S12O0 p w inside
  · subst k
    have same : P768L29748S15O0.box = b := Option.some.inj (sourceP768L29748S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0202.rowP768L29748S15O0 p w inside
  · subst k
    have same : P768L29748S16O0.box = b := Option.some.inj (sourceP768L29748S16O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0202.rowP768L29748S16O0 p w inside
  · subst k
    have same : P768L29754S2O0.box = b := Option.some.inj (sourceP768L29754S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0202.rowP768L29754S2O0 p w inside
  · subst k
    have same : P768L29754S12O0.box = b := Option.some.inj (sourceP768L29754S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0202.rowP768L29754S12O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0202
