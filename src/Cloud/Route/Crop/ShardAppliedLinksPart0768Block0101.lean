import Cloud.Route.Crop.AppliedLinksPart0768Block0101
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0101
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,27491,26,0),P768L27491S26O0.box),((768,27491,27,0),P768L27491S27O0.box),((768,27491,28,0),P768L27491S28O0.box),((768,27491,29,0),P768L27491S29O0.box),((768,27491,30,0),P768L27491S30O0.box),((768,27491,31,0),P768L27491S31O0.box),((768,27491,32,0),P768L27491S32O0.box),((768,27491,34,0),P768L27491S34O0.box),((768,27491,35,0),P768L27491S35O0.box),((768,27491,38,0),P768L27491S38O0.box),((768,27492,4,0),P768L27492S4O0.box),((768,27492,5,0),P768L27492S5O0.box),((768,27492,8,0),P768L27492S8O0.box),((768,27492,12,0),P768L27492S12O0.box),((768,27492,24,0),P768L27492S24O0.box),((768,27493,0,0),P768L27493S0O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L27491S26O0 : source (768,27491,26,0) = some P768L27491S26O0.box := by decide +kernel
theorem sourceP768L27491S27O0 : source (768,27491,27,0) = some P768L27491S27O0.box := by decide +kernel
theorem sourceP768L27491S28O0 : source (768,27491,28,0) = some P768L27491S28O0.box := by decide +kernel
theorem sourceP768L27491S29O0 : source (768,27491,29,0) = some P768L27491S29O0.box := by decide +kernel
theorem sourceP768L27491S30O0 : source (768,27491,30,0) = some P768L27491S30O0.box := by decide +kernel
theorem sourceP768L27491S31O0 : source (768,27491,31,0) = some P768L27491S31O0.box := by decide +kernel
theorem sourceP768L27491S32O0 : source (768,27491,32,0) = some P768L27491S32O0.box := by decide +kernel
theorem sourceP768L27491S34O0 : source (768,27491,34,0) = some P768L27491S34O0.box := by decide +kernel
theorem sourceP768L27491S35O0 : source (768,27491,35,0) = some P768L27491S35O0.box := by decide +kernel
theorem sourceP768L27491S38O0 : source (768,27491,38,0) = some P768L27491S38O0.box := by decide +kernel
theorem sourceP768L27492S4O0 : source (768,27492,4,0) = some P768L27492S4O0.box := by decide +kernel
theorem sourceP768L27492S5O0 : source (768,27492,5,0) = some P768L27492S5O0.box := by decide +kernel
theorem sourceP768L27492S8O0 : source (768,27492,8,0) = some P768L27492S8O0.box := by decide +kernel
theorem sourceP768L27492S12O0 : source (768,27492,12,0) = some P768L27492S12O0.box := by decide +kernel
theorem sourceP768L27492S24O0 : source (768,27492,24,0) = some P768L27492S24O0.box := by decide +kernel
theorem sourceP768L27493S0O0 : source (768,27493,0,0) = some P768L27493S0O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,27491,26,0) ∨ k = (768,27491,27,0) ∨ k = (768,27491,28,0) ∨ k = (768,27491,29,0) ∨ k = (768,27491,30,0) ∨ k = (768,27491,31,0) ∨ k = (768,27491,32,0) ∨ k = (768,27491,34,0) ∨ k = (768,27491,35,0) ∨ k = (768,27491,38,0) ∨ k = (768,27492,4,0) ∨ k = (768,27492,5,0) ∨ k = (768,27492,8,0) ∨ k = (768,27492,12,0) ∨ k = (768,27492,24,0) ∨ k = (768,27493,0,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L27491S26O0.box = b := Option.some.inj (sourceP768L27491S26O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0101.rowP768L27491S26O0 p w inside
  · subst k
    have same : P768L27491S27O0.box = b := Option.some.inj (sourceP768L27491S27O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0101.rowP768L27491S27O0 p w inside
  · subst k
    have same : P768L27491S28O0.box = b := Option.some.inj (sourceP768L27491S28O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0101.rowP768L27491S28O0 p w inside
  · subst k
    have same : P768L27491S29O0.box = b := Option.some.inj (sourceP768L27491S29O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0101.rowP768L27491S29O0 p w inside
  · subst k
    have same : P768L27491S30O0.box = b := Option.some.inj (sourceP768L27491S30O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0101.rowP768L27491S30O0 p w inside
  · subst k
    have same : P768L27491S31O0.box = b := Option.some.inj (sourceP768L27491S31O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0101.rowP768L27491S31O0 p w inside
  · subst k
    have same : P768L27491S32O0.box = b := Option.some.inj (sourceP768L27491S32O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0101.rowP768L27491S32O0 p w inside
  · subst k
    have same : P768L27491S34O0.box = b := Option.some.inj (sourceP768L27491S34O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0101.rowP768L27491S34O0 p w inside
  · subst k
    have same : P768L27491S35O0.box = b := Option.some.inj (sourceP768L27491S35O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0101.rowP768L27491S35O0 p w inside
  · subst k
    have same : P768L27491S38O0.box = b := Option.some.inj (sourceP768L27491S38O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0101.rowP768L27491S38O0 p w inside
  · subst k
    have same : P768L27492S4O0.box = b := Option.some.inj (sourceP768L27492S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0101.rowP768L27492S4O0 p w inside
  · subst k
    have same : P768L27492S5O0.box = b := Option.some.inj (sourceP768L27492S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0101.rowP768L27492S5O0 p w inside
  · subst k
    have same : P768L27492S8O0.box = b := Option.some.inj (sourceP768L27492S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0101.rowP768L27492S8O0 p w inside
  · subst k
    have same : P768L27492S12O0.box = b := Option.some.inj (sourceP768L27492S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0101.rowP768L27492S12O0 p w inside
  · subst k
    have same : P768L27492S24O0.box = b := Option.some.inj (sourceP768L27492S24O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0101.rowP768L27492S24O0 p w inside
  · subst k
    have same : P768L27493S0O0.box = b := Option.some.inj (sourceP768L27493S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0101.rowP768L27493S0O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0101
