import Cloud.Route.Crop.AppliedLinksPart0768Block0098
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0098
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,27489,2,0),P768L27489S2O0.box),((768,27489,3,0),P768L27489S3O0.box),((768,27489,6,0),P768L27489S6O0.box),((768,27489,12,0),P768L27489S12O0.box),((768,27489,20,0),P768L27489S20O0.box),((768,27489,26,0),P768L27489S26O0.box),((768,27489,31,0),P768L27489S31O0.box),((768,27489,37,0),P768L27489S37O0.box),((768,27490,0,0),P768L27490S0O0.box),((768,27490,1,0),P768L27490S1O0.box),((768,27490,2,0),P768L27490S2O0.box),((768,27490,3,0),P768L27490S3O0.box),((768,27490,4,0),P768L27490S4O0.box),((768,27490,5,0),P768L27490S5O0.box),((768,27490,6,0),P768L27490S6O0.box),((768,27490,7,0),P768L27490S7O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L27489S2O0 : source (768,27489,2,0) = some P768L27489S2O0.box := by decide +kernel
theorem sourceP768L27489S3O0 : source (768,27489,3,0) = some P768L27489S3O0.box := by decide +kernel
theorem sourceP768L27489S6O0 : source (768,27489,6,0) = some P768L27489S6O0.box := by decide +kernel
theorem sourceP768L27489S12O0 : source (768,27489,12,0) = some P768L27489S12O0.box := by decide +kernel
theorem sourceP768L27489S20O0 : source (768,27489,20,0) = some P768L27489S20O0.box := by decide +kernel
theorem sourceP768L27489S26O0 : source (768,27489,26,0) = some P768L27489S26O0.box := by decide +kernel
theorem sourceP768L27489S31O0 : source (768,27489,31,0) = some P768L27489S31O0.box := by decide +kernel
theorem sourceP768L27489S37O0 : source (768,27489,37,0) = some P768L27489S37O0.box := by decide +kernel
theorem sourceP768L27490S0O0 : source (768,27490,0,0) = some P768L27490S0O0.box := by decide +kernel
theorem sourceP768L27490S1O0 : source (768,27490,1,0) = some P768L27490S1O0.box := by decide +kernel
theorem sourceP768L27490S2O0 : source (768,27490,2,0) = some P768L27490S2O0.box := by decide +kernel
theorem sourceP768L27490S3O0 : source (768,27490,3,0) = some P768L27490S3O0.box := by decide +kernel
theorem sourceP768L27490S4O0 : source (768,27490,4,0) = some P768L27490S4O0.box := by decide +kernel
theorem sourceP768L27490S5O0 : source (768,27490,5,0) = some P768L27490S5O0.box := by decide +kernel
theorem sourceP768L27490S6O0 : source (768,27490,6,0) = some P768L27490S6O0.box := by decide +kernel
theorem sourceP768L27490S7O0 : source (768,27490,7,0) = some P768L27490S7O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,27489,2,0) ∨ k = (768,27489,3,0) ∨ k = (768,27489,6,0) ∨ k = (768,27489,12,0) ∨ k = (768,27489,20,0) ∨ k = (768,27489,26,0) ∨ k = (768,27489,31,0) ∨ k = (768,27489,37,0) ∨ k = (768,27490,0,0) ∨ k = (768,27490,1,0) ∨ k = (768,27490,2,0) ∨ k = (768,27490,3,0) ∨ k = (768,27490,4,0) ∨ k = (768,27490,5,0) ∨ k = (768,27490,6,0) ∨ k = (768,27490,7,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L27489S2O0.box = b := Option.some.inj (sourceP768L27489S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0098.rowP768L27489S2O0 p w inside
  · subst k
    have same : P768L27489S3O0.box = b := Option.some.inj (sourceP768L27489S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0098.rowP768L27489S3O0 p w inside
  · subst k
    have same : P768L27489S6O0.box = b := Option.some.inj (sourceP768L27489S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0098.rowP768L27489S6O0 p w inside
  · subst k
    have same : P768L27489S12O0.box = b := Option.some.inj (sourceP768L27489S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0098.rowP768L27489S12O0 p w inside
  · subst k
    have same : P768L27489S20O0.box = b := Option.some.inj (sourceP768L27489S20O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0098.rowP768L27489S20O0 p w inside
  · subst k
    have same : P768L27489S26O0.box = b := Option.some.inj (sourceP768L27489S26O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0098.rowP768L27489S26O0 p w inside
  · subst k
    have same : P768L27489S31O0.box = b := Option.some.inj (sourceP768L27489S31O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0098.rowP768L27489S31O0 p w inside
  · subst k
    have same : P768L27489S37O0.box = b := Option.some.inj (sourceP768L27489S37O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0098.rowP768L27489S37O0 p w inside
  · subst k
    have same : P768L27490S0O0.box = b := Option.some.inj (sourceP768L27490S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0098.rowP768L27490S0O0 p w inside
  · subst k
    have same : P768L27490S1O0.box = b := Option.some.inj (sourceP768L27490S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0098.rowP768L27490S1O0 p w inside
  · subst k
    have same : P768L27490S2O0.box = b := Option.some.inj (sourceP768L27490S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0098.rowP768L27490S2O0 p w inside
  · subst k
    have same : P768L27490S3O0.box = b := Option.some.inj (sourceP768L27490S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0098.rowP768L27490S3O0 p w inside
  · subst k
    have same : P768L27490S4O0.box = b := Option.some.inj (sourceP768L27490S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0098.rowP768L27490S4O0 p w inside
  · subst k
    have same : P768L27490S5O0.box = b := Option.some.inj (sourceP768L27490S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0098.rowP768L27490S5O0 p w inside
  · subst k
    have same : P768L27490S6O0.box = b := Option.some.inj (sourceP768L27490S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0098.rowP768L27490S6O0 p w inside
  · subst k
    have same : P768L27490S7O0.box = b := Option.some.inj (sourceP768L27490S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0098.rowP768L27490S7O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0098
