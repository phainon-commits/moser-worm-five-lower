import Cloud.Route.Crop.AppliedLinksPart0768Block0295
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0295
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,36486,34,0),P768L36486S34O0.box),((768,36486,37,0),P768L36486S37O0.box),((768,36488,0,0),P768L36488S0O0.box),((768,36488,1,0),P768L36488S1O0.box),((768,36488,2,0),P768L36488S2O0.box),((768,36488,3,0),P768L36488S3O0.box),((768,36488,4,0),P768L36488S4O0.box),((768,36488,16,0),P768L36488S16O0.box),((768,36488,17,0),P768L36488S17O0.box),((768,36488,18,0),P768L36488S18O0.box),((768,36488,21,0),P768L36488S21O0.box),((768,36488,23,0),P768L36488S23O0.box),((768,36488,24,0),P768L36488S24O0.box),((768,36488,25,0),P768L36488S25O0.box),((768,36491,2,0),P768L36491S2O0.box),((768,36491,3,0),P768L36491S3O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L36486S34O0 : source (768,36486,34,0) = some P768L36486S34O0.box := by decide +kernel
theorem sourceP768L36486S37O0 : source (768,36486,37,0) = some P768L36486S37O0.box := by decide +kernel
theorem sourceP768L36488S0O0 : source (768,36488,0,0) = some P768L36488S0O0.box := by decide +kernel
theorem sourceP768L36488S1O0 : source (768,36488,1,0) = some P768L36488S1O0.box := by decide +kernel
theorem sourceP768L36488S2O0 : source (768,36488,2,0) = some P768L36488S2O0.box := by decide +kernel
theorem sourceP768L36488S3O0 : source (768,36488,3,0) = some P768L36488S3O0.box := by decide +kernel
theorem sourceP768L36488S4O0 : source (768,36488,4,0) = some P768L36488S4O0.box := by decide +kernel
theorem sourceP768L36488S16O0 : source (768,36488,16,0) = some P768L36488S16O0.box := by decide +kernel
theorem sourceP768L36488S17O0 : source (768,36488,17,0) = some P768L36488S17O0.box := by decide +kernel
theorem sourceP768L36488S18O0 : source (768,36488,18,0) = some P768L36488S18O0.box := by decide +kernel
theorem sourceP768L36488S21O0 : source (768,36488,21,0) = some P768L36488S21O0.box := by decide +kernel
theorem sourceP768L36488S23O0 : source (768,36488,23,0) = some P768L36488S23O0.box := by decide +kernel
theorem sourceP768L36488S24O0 : source (768,36488,24,0) = some P768L36488S24O0.box := by decide +kernel
theorem sourceP768L36488S25O0 : source (768,36488,25,0) = some P768L36488S25O0.box := by decide +kernel
theorem sourceP768L36491S2O0 : source (768,36491,2,0) = some P768L36491S2O0.box := by decide +kernel
theorem sourceP768L36491S3O0 : source (768,36491,3,0) = some P768L36491S3O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,36486,34,0) ∨ k = (768,36486,37,0) ∨ k = (768,36488,0,0) ∨ k = (768,36488,1,0) ∨ k = (768,36488,2,0) ∨ k = (768,36488,3,0) ∨ k = (768,36488,4,0) ∨ k = (768,36488,16,0) ∨ k = (768,36488,17,0) ∨ k = (768,36488,18,0) ∨ k = (768,36488,21,0) ∨ k = (768,36488,23,0) ∨ k = (768,36488,24,0) ∨ k = (768,36488,25,0) ∨ k = (768,36491,2,0) ∨ k = (768,36491,3,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L36486S34O0.box = b := Option.some.inj (sourceP768L36486S34O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0295.rowP768L36486S34O0 p w inside
  · subst k
    have same : P768L36486S37O0.box = b := Option.some.inj (sourceP768L36486S37O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0295.rowP768L36486S37O0 p w inside
  · subst k
    have same : P768L36488S0O0.box = b := Option.some.inj (sourceP768L36488S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0295.rowP768L36488S0O0 p w inside
  · subst k
    have same : P768L36488S1O0.box = b := Option.some.inj (sourceP768L36488S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0295.rowP768L36488S1O0 p w inside
  · subst k
    have same : P768L36488S2O0.box = b := Option.some.inj (sourceP768L36488S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0295.rowP768L36488S2O0 p w inside
  · subst k
    have same : P768L36488S3O0.box = b := Option.some.inj (sourceP768L36488S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0295.rowP768L36488S3O0 p w inside
  · subst k
    have same : P768L36488S4O0.box = b := Option.some.inj (sourceP768L36488S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0295.rowP768L36488S4O0 p w inside
  · subst k
    have same : P768L36488S16O0.box = b := Option.some.inj (sourceP768L36488S16O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0295.rowP768L36488S16O0 p w inside
  · subst k
    have same : P768L36488S17O0.box = b := Option.some.inj (sourceP768L36488S17O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0295.rowP768L36488S17O0 p w inside
  · subst k
    have same : P768L36488S18O0.box = b := Option.some.inj (sourceP768L36488S18O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0295.rowP768L36488S18O0 p w inside
  · subst k
    have same : P768L36488S21O0.box = b := Option.some.inj (sourceP768L36488S21O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0295.rowP768L36488S21O0 p w inside
  · subst k
    have same : P768L36488S23O0.box = b := Option.some.inj (sourceP768L36488S23O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0295.rowP768L36488S23O0 p w inside
  · subst k
    have same : P768L36488S24O0.box = b := Option.some.inj (sourceP768L36488S24O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0295.rowP768L36488S24O0 p w inside
  · subst k
    have same : P768L36488S25O0.box = b := Option.some.inj (sourceP768L36488S25O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0295.rowP768L36488S25O0 p w inside
  · subst k
    have same : P768L36491S2O0.box = b := Option.some.inj (sourceP768L36491S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0295.rowP768L36491S2O0 p w inside
  · subst k
    have same : P768L36491S3O0.box = b := Option.some.inj (sourceP768L36491S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0295.rowP768L36491S3O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0295
