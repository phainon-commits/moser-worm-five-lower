import Cloud.Route.Crop.AppliedLinksPart0768Block0123
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0123
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,27548,21,0),P768L27548S21O0.box),((768,27548,24,0),P768L27548S24O0.box),((768,27548,25,0),P768L27548S25O0.box),((768,27548,26,0),P768L27548S26O0.box),((768,27548,29,0),P768L27548S29O0.box),((768,27548,30,0),P768L27548S30O0.box),((768,27548,31,0),P768L27548S31O0.box),((768,27549,1,0),P768L27549S1O0.box),((768,27549,3,0),P768L27549S3O0.box),((768,27549,4,0),P768L27549S4O0.box),((768,27551,0,0),P768L27551S0O0.box),((768,27551,1,0),P768L27551S1O0.box),((768,27551,2,0),P768L27551S2O0.box),((768,27551,3,0),P768L27551S3O0.box),((768,27551,4,0),P768L27551S4O0.box),((768,27551,5,0),P768L27551S5O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L27548S21O0 : source (768,27548,21,0) = some P768L27548S21O0.box := by decide +kernel
theorem sourceP768L27548S24O0 : source (768,27548,24,0) = some P768L27548S24O0.box := by decide +kernel
theorem sourceP768L27548S25O0 : source (768,27548,25,0) = some P768L27548S25O0.box := by decide +kernel
theorem sourceP768L27548S26O0 : source (768,27548,26,0) = some P768L27548S26O0.box := by decide +kernel
theorem sourceP768L27548S29O0 : source (768,27548,29,0) = some P768L27548S29O0.box := by decide +kernel
theorem sourceP768L27548S30O0 : source (768,27548,30,0) = some P768L27548S30O0.box := by decide +kernel
theorem sourceP768L27548S31O0 : source (768,27548,31,0) = some P768L27548S31O0.box := by decide +kernel
theorem sourceP768L27549S1O0 : source (768,27549,1,0) = some P768L27549S1O0.box := by decide +kernel
theorem sourceP768L27549S3O0 : source (768,27549,3,0) = some P768L27549S3O0.box := by decide +kernel
theorem sourceP768L27549S4O0 : source (768,27549,4,0) = some P768L27549S4O0.box := by decide +kernel
theorem sourceP768L27551S0O0 : source (768,27551,0,0) = some P768L27551S0O0.box := by decide +kernel
theorem sourceP768L27551S1O0 : source (768,27551,1,0) = some P768L27551S1O0.box := by decide +kernel
theorem sourceP768L27551S2O0 : source (768,27551,2,0) = some P768L27551S2O0.box := by decide +kernel
theorem sourceP768L27551S3O0 : source (768,27551,3,0) = some P768L27551S3O0.box := by decide +kernel
theorem sourceP768L27551S4O0 : source (768,27551,4,0) = some P768L27551S4O0.box := by decide +kernel
theorem sourceP768L27551S5O0 : source (768,27551,5,0) = some P768L27551S5O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,27548,21,0) ∨ k = (768,27548,24,0) ∨ k = (768,27548,25,0) ∨ k = (768,27548,26,0) ∨ k = (768,27548,29,0) ∨ k = (768,27548,30,0) ∨ k = (768,27548,31,0) ∨ k = (768,27549,1,0) ∨ k = (768,27549,3,0) ∨ k = (768,27549,4,0) ∨ k = (768,27551,0,0) ∨ k = (768,27551,1,0) ∨ k = (768,27551,2,0) ∨ k = (768,27551,3,0) ∨ k = (768,27551,4,0) ∨ k = (768,27551,5,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L27548S21O0.box = b := Option.some.inj (sourceP768L27548S21O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0123.rowP768L27548S21O0 p w inside
  · subst k
    have same : P768L27548S24O0.box = b := Option.some.inj (sourceP768L27548S24O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0123.rowP768L27548S24O0 p w inside
  · subst k
    have same : P768L27548S25O0.box = b := Option.some.inj (sourceP768L27548S25O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0123.rowP768L27548S25O0 p w inside
  · subst k
    have same : P768L27548S26O0.box = b := Option.some.inj (sourceP768L27548S26O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0123.rowP768L27548S26O0 p w inside
  · subst k
    have same : P768L27548S29O0.box = b := Option.some.inj (sourceP768L27548S29O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0123.rowP768L27548S29O0 p w inside
  · subst k
    have same : P768L27548S30O0.box = b := Option.some.inj (sourceP768L27548S30O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0123.rowP768L27548S30O0 p w inside
  · subst k
    have same : P768L27548S31O0.box = b := Option.some.inj (sourceP768L27548S31O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0123.rowP768L27548S31O0 p w inside
  · subst k
    have same : P768L27549S1O0.box = b := Option.some.inj (sourceP768L27549S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0123.rowP768L27549S1O0 p w inside
  · subst k
    have same : P768L27549S3O0.box = b := Option.some.inj (sourceP768L27549S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0123.rowP768L27549S3O0 p w inside
  · subst k
    have same : P768L27549S4O0.box = b := Option.some.inj (sourceP768L27549S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0123.rowP768L27549S4O0 p w inside
  · subst k
    have same : P768L27551S0O0.box = b := Option.some.inj (sourceP768L27551S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0123.rowP768L27551S0O0 p w inside
  · subst k
    have same : P768L27551S1O0.box = b := Option.some.inj (sourceP768L27551S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0123.rowP768L27551S1O0 p w inside
  · subst k
    have same : P768L27551S2O0.box = b := Option.some.inj (sourceP768L27551S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0123.rowP768L27551S2O0 p w inside
  · subst k
    have same : P768L27551S3O0.box = b := Option.some.inj (sourceP768L27551S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0123.rowP768L27551S3O0 p w inside
  · subst k
    have same : P768L27551S4O0.box = b := Option.some.inj (sourceP768L27551S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0123.rowP768L27551S4O0 p w inside
  · subst k
    have same : P768L27551S5O0.box = b := Option.some.inj (sourceP768L27551S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0123.rowP768L27551S5O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0123
