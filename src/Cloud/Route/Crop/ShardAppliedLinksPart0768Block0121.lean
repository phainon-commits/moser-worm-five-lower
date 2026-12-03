import Cloud.Route.Crop.AppliedLinksPart0768Block0121
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0121
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,27547,9,0),P768L27547S9O0.box),((768,27547,10,0),P768L27547S10O0.box),((768,27547,14,0),P768L27547S14O0.box),((768,27547,15,0),P768L27547S15O0.box),((768,27547,18,0),P768L27547S18O0.box),((768,27547,22,0),P768L27547S22O0.box),((768,27547,25,0),P768L27547S25O0.box),((768,27547,26,0),P768L27547S26O0.box),((768,27547,27,0),P768L27547S27O0.box),((768,27547,28,0),P768L27547S28O0.box),((768,27547,29,0),P768L27547S29O0.box),((768,27547,30,0),P768L27547S30O0.box),((768,27547,31,0),P768L27547S31O0.box),((768,27548,0,0),P768L27548S0O0.box),((768,27548,1,0),P768L27548S1O0.box),((768,27548,2,0),P768L27548S2O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L27547S9O0 : source (768,27547,9,0) = some P768L27547S9O0.box := by decide +kernel
theorem sourceP768L27547S10O0 : source (768,27547,10,0) = some P768L27547S10O0.box := by decide +kernel
theorem sourceP768L27547S14O0 : source (768,27547,14,0) = some P768L27547S14O0.box := by decide +kernel
theorem sourceP768L27547S15O0 : source (768,27547,15,0) = some P768L27547S15O0.box := by decide +kernel
theorem sourceP768L27547S18O0 : source (768,27547,18,0) = some P768L27547S18O0.box := by decide +kernel
theorem sourceP768L27547S22O0 : source (768,27547,22,0) = some P768L27547S22O0.box := by decide +kernel
theorem sourceP768L27547S25O0 : source (768,27547,25,0) = some P768L27547S25O0.box := by decide +kernel
theorem sourceP768L27547S26O0 : source (768,27547,26,0) = some P768L27547S26O0.box := by decide +kernel
theorem sourceP768L27547S27O0 : source (768,27547,27,0) = some P768L27547S27O0.box := by decide +kernel
theorem sourceP768L27547S28O0 : source (768,27547,28,0) = some P768L27547S28O0.box := by decide +kernel
theorem sourceP768L27547S29O0 : source (768,27547,29,0) = some P768L27547S29O0.box := by decide +kernel
theorem sourceP768L27547S30O0 : source (768,27547,30,0) = some P768L27547S30O0.box := by decide +kernel
theorem sourceP768L27547S31O0 : source (768,27547,31,0) = some P768L27547S31O0.box := by decide +kernel
theorem sourceP768L27548S0O0 : source (768,27548,0,0) = some P768L27548S0O0.box := by decide +kernel
theorem sourceP768L27548S1O0 : source (768,27548,1,0) = some P768L27548S1O0.box := by decide +kernel
theorem sourceP768L27548S2O0 : source (768,27548,2,0) = some P768L27548S2O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,27547,9,0) ∨ k = (768,27547,10,0) ∨ k = (768,27547,14,0) ∨ k = (768,27547,15,0) ∨ k = (768,27547,18,0) ∨ k = (768,27547,22,0) ∨ k = (768,27547,25,0) ∨ k = (768,27547,26,0) ∨ k = (768,27547,27,0) ∨ k = (768,27547,28,0) ∨ k = (768,27547,29,0) ∨ k = (768,27547,30,0) ∨ k = (768,27547,31,0) ∨ k = (768,27548,0,0) ∨ k = (768,27548,1,0) ∨ k = (768,27548,2,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L27547S9O0.box = b := Option.some.inj (sourceP768L27547S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0121.rowP768L27547S9O0 p w inside
  · subst k
    have same : P768L27547S10O0.box = b := Option.some.inj (sourceP768L27547S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0121.rowP768L27547S10O0 p w inside
  · subst k
    have same : P768L27547S14O0.box = b := Option.some.inj (sourceP768L27547S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0121.rowP768L27547S14O0 p w inside
  · subst k
    have same : P768L27547S15O0.box = b := Option.some.inj (sourceP768L27547S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0121.rowP768L27547S15O0 p w inside
  · subst k
    have same : P768L27547S18O0.box = b := Option.some.inj (sourceP768L27547S18O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0121.rowP768L27547S18O0 p w inside
  · subst k
    have same : P768L27547S22O0.box = b := Option.some.inj (sourceP768L27547S22O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0121.rowP768L27547S22O0 p w inside
  · subst k
    have same : P768L27547S25O0.box = b := Option.some.inj (sourceP768L27547S25O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0121.rowP768L27547S25O0 p w inside
  · subst k
    have same : P768L27547S26O0.box = b := Option.some.inj (sourceP768L27547S26O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0121.rowP768L27547S26O0 p w inside
  · subst k
    have same : P768L27547S27O0.box = b := Option.some.inj (sourceP768L27547S27O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0121.rowP768L27547S27O0 p w inside
  · subst k
    have same : P768L27547S28O0.box = b := Option.some.inj (sourceP768L27547S28O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0121.rowP768L27547S28O0 p w inside
  · subst k
    have same : P768L27547S29O0.box = b := Option.some.inj (sourceP768L27547S29O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0121.rowP768L27547S29O0 p w inside
  · subst k
    have same : P768L27547S30O0.box = b := Option.some.inj (sourceP768L27547S30O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0121.rowP768L27547S30O0 p w inside
  · subst k
    have same : P768L27547S31O0.box = b := Option.some.inj (sourceP768L27547S31O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0121.rowP768L27547S31O0 p w inside
  · subst k
    have same : P768L27548S0O0.box = b := Option.some.inj (sourceP768L27548S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0121.rowP768L27548S0O0 p w inside
  · subst k
    have same : P768L27548S1O0.box = b := Option.some.inj (sourceP768L27548S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0121.rowP768L27548S1O0 p w inside
  · subst k
    have same : P768L27548S2O0.box = b := Option.some.inj (sourceP768L27548S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0121.rowP768L27548S2O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0121
