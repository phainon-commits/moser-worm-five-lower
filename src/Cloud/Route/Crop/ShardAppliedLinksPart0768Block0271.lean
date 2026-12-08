import Cloud.Route.Crop.AppliedLinksPart0768Block0271
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0271
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,34883,0,0),P768L34883S0O0.box),((768,34883,1,0),P768L34883S1O0.box),((768,34883,2,0),P768L34883S2O0.box),((768,34883,3,0),P768L34883S3O0.box),((768,34883,4,0),P768L34883S4O0.box),((768,34883,5,0),P768L34883S5O0.box),((768,34883,6,0),P768L34883S6O0.box),((768,34883,7,0),P768L34883S7O0.box),((768,34883,14,0),P768L34883S14O0.box),((768,34883,15,0),P768L34883S15O0.box),((768,34883,17,0),P768L34883S17O0.box),((768,34883,18,0),P768L34883S18O0.box),((768,34883,25,0),P768L34883S25O0.box),((768,34883,26,0),P768L34883S26O0.box),((768,34883,27,0),P768L34883S27O0.box),((768,34883,28,0),P768L34883S28O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L34883S0O0 : source (768,34883,0,0) = some P768L34883S0O0.box := by decide +kernel
theorem sourceP768L34883S1O0 : source (768,34883,1,0) = some P768L34883S1O0.box := by decide +kernel
theorem sourceP768L34883S2O0 : source (768,34883,2,0) = some P768L34883S2O0.box := by decide +kernel
theorem sourceP768L34883S3O0 : source (768,34883,3,0) = some P768L34883S3O0.box := by decide +kernel
theorem sourceP768L34883S4O0 : source (768,34883,4,0) = some P768L34883S4O0.box := by decide +kernel
theorem sourceP768L34883S5O0 : source (768,34883,5,0) = some P768L34883S5O0.box := by decide +kernel
theorem sourceP768L34883S6O0 : source (768,34883,6,0) = some P768L34883S6O0.box := by decide +kernel
theorem sourceP768L34883S7O0 : source (768,34883,7,0) = some P768L34883S7O0.box := by decide +kernel
theorem sourceP768L34883S14O0 : source (768,34883,14,0) = some P768L34883S14O0.box := by decide +kernel
theorem sourceP768L34883S15O0 : source (768,34883,15,0) = some P768L34883S15O0.box := by decide +kernel
theorem sourceP768L34883S17O0 : source (768,34883,17,0) = some P768L34883S17O0.box := by decide +kernel
theorem sourceP768L34883S18O0 : source (768,34883,18,0) = some P768L34883S18O0.box := by decide +kernel
theorem sourceP768L34883S25O0 : source (768,34883,25,0) = some P768L34883S25O0.box := by decide +kernel
theorem sourceP768L34883S26O0 : source (768,34883,26,0) = some P768L34883S26O0.box := by decide +kernel
theorem sourceP768L34883S27O0 : source (768,34883,27,0) = some P768L34883S27O0.box := by decide +kernel
theorem sourceP768L34883S28O0 : source (768,34883,28,0) = some P768L34883S28O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,34883,0,0) ∨ k = (768,34883,1,0) ∨ k = (768,34883,2,0) ∨ k = (768,34883,3,0) ∨ k = (768,34883,4,0) ∨ k = (768,34883,5,0) ∨ k = (768,34883,6,0) ∨ k = (768,34883,7,0) ∨ k = (768,34883,14,0) ∨ k = (768,34883,15,0) ∨ k = (768,34883,17,0) ∨ k = (768,34883,18,0) ∨ k = (768,34883,25,0) ∨ k = (768,34883,26,0) ∨ k = (768,34883,27,0) ∨ k = (768,34883,28,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L34883S0O0.box = b := Option.some.inj (sourceP768L34883S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0271.rowP768L34883S0O0 p w inside
  · subst k
    have same : P768L34883S1O0.box = b := Option.some.inj (sourceP768L34883S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0271.rowP768L34883S1O0 p w inside
  · subst k
    have same : P768L34883S2O0.box = b := Option.some.inj (sourceP768L34883S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0271.rowP768L34883S2O0 p w inside
  · subst k
    have same : P768L34883S3O0.box = b := Option.some.inj (sourceP768L34883S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0271.rowP768L34883S3O0 p w inside
  · subst k
    have same : P768L34883S4O0.box = b := Option.some.inj (sourceP768L34883S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0271.rowP768L34883S4O0 p w inside
  · subst k
    have same : P768L34883S5O0.box = b := Option.some.inj (sourceP768L34883S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0271.rowP768L34883S5O0 p w inside
  · subst k
    have same : P768L34883S6O0.box = b := Option.some.inj (sourceP768L34883S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0271.rowP768L34883S6O0 p w inside
  · subst k
    have same : P768L34883S7O0.box = b := Option.some.inj (sourceP768L34883S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0271.rowP768L34883S7O0 p w inside
  · subst k
    have same : P768L34883S14O0.box = b := Option.some.inj (sourceP768L34883S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0271.rowP768L34883S14O0 p w inside
  · subst k
    have same : P768L34883S15O0.box = b := Option.some.inj (sourceP768L34883S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0271.rowP768L34883S15O0 p w inside
  · subst k
    have same : P768L34883S17O0.box = b := Option.some.inj (sourceP768L34883S17O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0271.rowP768L34883S17O0 p w inside
  · subst k
    have same : P768L34883S18O0.box = b := Option.some.inj (sourceP768L34883S18O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0271.rowP768L34883S18O0 p w inside
  · subst k
    have same : P768L34883S25O0.box = b := Option.some.inj (sourceP768L34883S25O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0271.rowP768L34883S25O0 p w inside
  · subst k
    have same : P768L34883S26O0.box = b := Option.some.inj (sourceP768L34883S26O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0271.rowP768L34883S26O0 p w inside
  · subst k
    have same : P768L34883S27O0.box = b := Option.some.inj (sourceP768L34883S27O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0271.rowP768L34883S27O0 p w inside
  · subst k
    have same : P768L34883S28O0.box = b := Option.some.inj (sourceP768L34883S28O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0271.rowP768L34883S28O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0271
