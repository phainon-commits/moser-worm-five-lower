import Cloud.Route.Crop.AppliedLinksPart0768Block0100
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0100
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,27490,34,0),P768L27490S34O0.box),((768,27491,0,0),P768L27491S0O0.box),((768,27491,1,0),P768L27491S1O0.box),((768,27491,2,0),P768L27491S2O0.box),((768,27491,3,0),P768L27491S3O0.box),((768,27491,4,0),P768L27491S4O0.box),((768,27491,5,0),P768L27491S5O0.box),((768,27491,6,0),P768L27491S6O0.box),((768,27491,7,0),P768L27491S7O0.box),((768,27491,8,0),P768L27491S8O0.box),((768,27491,13,0),P768L27491S13O0.box),((768,27491,14,0),P768L27491S14O0.box),((768,27491,17,0),P768L27491S17O0.box),((768,27491,21,0),P768L27491S21O0.box),((768,27491,24,0),P768L27491S24O0.box),((768,27491,25,0),P768L27491S25O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L27490S34O0 : source (768,27490,34,0) = some P768L27490S34O0.box := by decide +kernel
theorem sourceP768L27491S0O0 : source (768,27491,0,0) = some P768L27491S0O0.box := by decide +kernel
theorem sourceP768L27491S1O0 : source (768,27491,1,0) = some P768L27491S1O0.box := by decide +kernel
theorem sourceP768L27491S2O0 : source (768,27491,2,0) = some P768L27491S2O0.box := by decide +kernel
theorem sourceP768L27491S3O0 : source (768,27491,3,0) = some P768L27491S3O0.box := by decide +kernel
theorem sourceP768L27491S4O0 : source (768,27491,4,0) = some P768L27491S4O0.box := by decide +kernel
theorem sourceP768L27491S5O0 : source (768,27491,5,0) = some P768L27491S5O0.box := by decide +kernel
theorem sourceP768L27491S6O0 : source (768,27491,6,0) = some P768L27491S6O0.box := by decide +kernel
theorem sourceP768L27491S7O0 : source (768,27491,7,0) = some P768L27491S7O0.box := by decide +kernel
theorem sourceP768L27491S8O0 : source (768,27491,8,0) = some P768L27491S8O0.box := by decide +kernel
theorem sourceP768L27491S13O0 : source (768,27491,13,0) = some P768L27491S13O0.box := by decide +kernel
theorem sourceP768L27491S14O0 : source (768,27491,14,0) = some P768L27491S14O0.box := by decide +kernel
theorem sourceP768L27491S17O0 : source (768,27491,17,0) = some P768L27491S17O0.box := by decide +kernel
theorem sourceP768L27491S21O0 : source (768,27491,21,0) = some P768L27491S21O0.box := by decide +kernel
theorem sourceP768L27491S24O0 : source (768,27491,24,0) = some P768L27491S24O0.box := by decide +kernel
theorem sourceP768L27491S25O0 : source (768,27491,25,0) = some P768L27491S25O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,27490,34,0) ∨ k = (768,27491,0,0) ∨ k = (768,27491,1,0) ∨ k = (768,27491,2,0) ∨ k = (768,27491,3,0) ∨ k = (768,27491,4,0) ∨ k = (768,27491,5,0) ∨ k = (768,27491,6,0) ∨ k = (768,27491,7,0) ∨ k = (768,27491,8,0) ∨ k = (768,27491,13,0) ∨ k = (768,27491,14,0) ∨ k = (768,27491,17,0) ∨ k = (768,27491,21,0) ∨ k = (768,27491,24,0) ∨ k = (768,27491,25,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L27490S34O0.box = b := Option.some.inj (sourceP768L27490S34O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0100.rowP768L27490S34O0 p w inside
  · subst k
    have same : P768L27491S0O0.box = b := Option.some.inj (sourceP768L27491S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0100.rowP768L27491S0O0 p w inside
  · subst k
    have same : P768L27491S1O0.box = b := Option.some.inj (sourceP768L27491S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0100.rowP768L27491S1O0 p w inside
  · subst k
    have same : P768L27491S2O0.box = b := Option.some.inj (sourceP768L27491S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0100.rowP768L27491S2O0 p w inside
  · subst k
    have same : P768L27491S3O0.box = b := Option.some.inj (sourceP768L27491S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0100.rowP768L27491S3O0 p w inside
  · subst k
    have same : P768L27491S4O0.box = b := Option.some.inj (sourceP768L27491S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0100.rowP768L27491S4O0 p w inside
  · subst k
    have same : P768L27491S5O0.box = b := Option.some.inj (sourceP768L27491S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0100.rowP768L27491S5O0 p w inside
  · subst k
    have same : P768L27491S6O0.box = b := Option.some.inj (sourceP768L27491S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0100.rowP768L27491S6O0 p w inside
  · subst k
    have same : P768L27491S7O0.box = b := Option.some.inj (sourceP768L27491S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0100.rowP768L27491S7O0 p w inside
  · subst k
    have same : P768L27491S8O0.box = b := Option.some.inj (sourceP768L27491S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0100.rowP768L27491S8O0 p w inside
  · subst k
    have same : P768L27491S13O0.box = b := Option.some.inj (sourceP768L27491S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0100.rowP768L27491S13O0 p w inside
  · subst k
    have same : P768L27491S14O0.box = b := Option.some.inj (sourceP768L27491S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0100.rowP768L27491S14O0 p w inside
  · subst k
    have same : P768L27491S17O0.box = b := Option.some.inj (sourceP768L27491S17O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0100.rowP768L27491S17O0 p w inside
  · subst k
    have same : P768L27491S21O0.box = b := Option.some.inj (sourceP768L27491S21O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0100.rowP768L27491S21O0 p w inside
  · subst k
    have same : P768L27491S24O0.box = b := Option.some.inj (sourceP768L27491S24O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0100.rowP768L27491S24O0 p w inside
  · subst k
    have same : P768L27491S25O0.box = b := Option.some.inj (sourceP768L27491S25O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0100.rowP768L27491S25O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0100
