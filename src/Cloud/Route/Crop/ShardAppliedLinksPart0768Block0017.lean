import Cloud.Route.Crop.AppliedLinksPart0768Block0017
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0017
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,14826,10,0),P768L14826S10O0.box),((768,14826,11,0),P768L14826S11O0.box),((768,14826,12,0),P768L14826S12O0.box),((768,14826,13,0),P768L14826S13O0.box),((768,14826,14,0),P768L14826S14O0.box),((768,14826,19,0),P768L14826S19O0.box),((768,14826,20,0),P768L14826S20O0.box),((768,14826,23,0),P768L14826S23O0.box),((768,14826,24,0),P768L14826S24O0.box),((768,14826,25,0),P768L14826S25O0.box),((768,14826,26,0),P768L14826S26O0.box),((768,14826,28,0),P768L14826S28O0.box),((768,14826,29,0),P768L14826S29O0.box),((768,14826,30,0),P768L14826S30O0.box),((768,14826,31,0),P768L14826S31O0.box),((768,14826,32,0),P768L14826S32O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L14826S10O0 : source (768,14826,10,0) = some P768L14826S10O0.box := by decide +kernel
theorem sourceP768L14826S11O0 : source (768,14826,11,0) = some P768L14826S11O0.box := by decide +kernel
theorem sourceP768L14826S12O0 : source (768,14826,12,0) = some P768L14826S12O0.box := by decide +kernel
theorem sourceP768L14826S13O0 : source (768,14826,13,0) = some P768L14826S13O0.box := by decide +kernel
theorem sourceP768L14826S14O0 : source (768,14826,14,0) = some P768L14826S14O0.box := by decide +kernel
theorem sourceP768L14826S19O0 : source (768,14826,19,0) = some P768L14826S19O0.box := by decide +kernel
theorem sourceP768L14826S20O0 : source (768,14826,20,0) = some P768L14826S20O0.box := by decide +kernel
theorem sourceP768L14826S23O0 : source (768,14826,23,0) = some P768L14826S23O0.box := by decide +kernel
theorem sourceP768L14826S24O0 : source (768,14826,24,0) = some P768L14826S24O0.box := by decide +kernel
theorem sourceP768L14826S25O0 : source (768,14826,25,0) = some P768L14826S25O0.box := by decide +kernel
theorem sourceP768L14826S26O0 : source (768,14826,26,0) = some P768L14826S26O0.box := by decide +kernel
theorem sourceP768L14826S28O0 : source (768,14826,28,0) = some P768L14826S28O0.box := by decide +kernel
theorem sourceP768L14826S29O0 : source (768,14826,29,0) = some P768L14826S29O0.box := by decide +kernel
theorem sourceP768L14826S30O0 : source (768,14826,30,0) = some P768L14826S30O0.box := by decide +kernel
theorem sourceP768L14826S31O0 : source (768,14826,31,0) = some P768L14826S31O0.box := by decide +kernel
theorem sourceP768L14826S32O0 : source (768,14826,32,0) = some P768L14826S32O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,14826,10,0) ∨ k = (768,14826,11,0) ∨ k = (768,14826,12,0) ∨ k = (768,14826,13,0) ∨ k = (768,14826,14,0) ∨ k = (768,14826,19,0) ∨ k = (768,14826,20,0) ∨ k = (768,14826,23,0) ∨ k = (768,14826,24,0) ∨ k = (768,14826,25,0) ∨ k = (768,14826,26,0) ∨ k = (768,14826,28,0) ∨ k = (768,14826,29,0) ∨ k = (768,14826,30,0) ∨ k = (768,14826,31,0) ∨ k = (768,14826,32,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L14826S10O0.box = b := Option.some.inj (sourceP768L14826S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0017.rowP768L14826S10O0 p w inside
  · subst k
    have same : P768L14826S11O0.box = b := Option.some.inj (sourceP768L14826S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0017.rowP768L14826S11O0 p w inside
  · subst k
    have same : P768L14826S12O0.box = b := Option.some.inj (sourceP768L14826S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0017.rowP768L14826S12O0 p w inside
  · subst k
    have same : P768L14826S13O0.box = b := Option.some.inj (sourceP768L14826S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0017.rowP768L14826S13O0 p w inside
  · subst k
    have same : P768L14826S14O0.box = b := Option.some.inj (sourceP768L14826S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0017.rowP768L14826S14O0 p w inside
  · subst k
    have same : P768L14826S19O0.box = b := Option.some.inj (sourceP768L14826S19O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0017.rowP768L14826S19O0 p w inside
  · subst k
    have same : P768L14826S20O0.box = b := Option.some.inj (sourceP768L14826S20O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0017.rowP768L14826S20O0 p w inside
  · subst k
    have same : P768L14826S23O0.box = b := Option.some.inj (sourceP768L14826S23O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0017.rowP768L14826S23O0 p w inside
  · subst k
    have same : P768L14826S24O0.box = b := Option.some.inj (sourceP768L14826S24O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0017.rowP768L14826S24O0 p w inside
  · subst k
    have same : P768L14826S25O0.box = b := Option.some.inj (sourceP768L14826S25O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0017.rowP768L14826S25O0 p w inside
  · subst k
    have same : P768L14826S26O0.box = b := Option.some.inj (sourceP768L14826S26O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0017.rowP768L14826S26O0 p w inside
  · subst k
    have same : P768L14826S28O0.box = b := Option.some.inj (sourceP768L14826S28O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0017.rowP768L14826S28O0 p w inside
  · subst k
    have same : P768L14826S29O0.box = b := Option.some.inj (sourceP768L14826S29O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0017.rowP768L14826S29O0 p w inside
  · subst k
    have same : P768L14826S30O0.box = b := Option.some.inj (sourceP768L14826S30O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0017.rowP768L14826S30O0 p w inside
  · subst k
    have same : P768L14826S31O0.box = b := Option.some.inj (sourceP768L14826S31O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0017.rowP768L14826S31O0 p w inside
  · subst k
    have same : P768L14826S32O0.box = b := Option.some.inj (sourceP768L14826S32O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0017.rowP768L14826S32O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0017
