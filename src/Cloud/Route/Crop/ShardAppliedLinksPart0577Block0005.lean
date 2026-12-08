import Cloud.Route.Crop.AppliedLinksPart0577Block0005
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0577Block0005
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((577,448,3,0),P577L448S3O0.box),((577,448,5,0),P577L448S5O0.box),((577,448,7,0),P577L448S7O0.box),((577,454,0,0),P577L454S0O0.box),((577,457,1,0),P577L457S1O0.box),((577,471,0,0),P577L471S0O0.box),((577,495,2,0),P577L495S2O0.box),((577,495,3,0),P577L495S3O0.box),((577,495,4,0),P577L495S4O0.box),((577,495,5,0),P577L495S5O0.box),((577,495,6,0),P577L495S6O0.box),((577,495,14,0),P577L495S14O0.box),((577,495,15,0),P577L495S15O0.box),((577,500,1,0),P577L500S1O0.box),((577,516,0,0),P577L516S0O0.box),((577,516,1,0),P577L516S1O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP577L448S3O0 : source (577,448,3,0) = some P577L448S3O0.box := by decide +kernel
theorem sourceP577L448S5O0 : source (577,448,5,0) = some P577L448S5O0.box := by decide +kernel
theorem sourceP577L448S7O0 : source (577,448,7,0) = some P577L448S7O0.box := by decide +kernel
theorem sourceP577L454S0O0 : source (577,454,0,0) = some P577L454S0O0.box := by decide +kernel
theorem sourceP577L457S1O0 : source (577,457,1,0) = some P577L457S1O0.box := by decide +kernel
theorem sourceP577L471S0O0 : source (577,471,0,0) = some P577L471S0O0.box := by decide +kernel
theorem sourceP577L495S2O0 : source (577,495,2,0) = some P577L495S2O0.box := by decide +kernel
theorem sourceP577L495S3O0 : source (577,495,3,0) = some P577L495S3O0.box := by decide +kernel
theorem sourceP577L495S4O0 : source (577,495,4,0) = some P577L495S4O0.box := by decide +kernel
theorem sourceP577L495S5O0 : source (577,495,5,0) = some P577L495S5O0.box := by decide +kernel
theorem sourceP577L495S6O0 : source (577,495,6,0) = some P577L495S6O0.box := by decide +kernel
theorem sourceP577L495S14O0 : source (577,495,14,0) = some P577L495S14O0.box := by decide +kernel
theorem sourceP577L495S15O0 : source (577,495,15,0) = some P577L495S15O0.box := by decide +kernel
theorem sourceP577L500S1O0 : source (577,500,1,0) = some P577L500S1O0.box := by decide +kernel
theorem sourceP577L516S0O0 : source (577,516,0,0) = some P577L516S0O0.box := by decide +kernel
theorem sourceP577L516S1O0 : source (577,516,1,0) = some P577L516S1O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (577,448,3,0) ∨ k = (577,448,5,0) ∨ k = (577,448,7,0) ∨ k = (577,454,0,0) ∨ k = (577,457,1,0) ∨ k = (577,471,0,0) ∨ k = (577,495,2,0) ∨ k = (577,495,3,0) ∨ k = (577,495,4,0) ∨ k = (577,495,5,0) ∨ k = (577,495,6,0) ∨ k = (577,495,14,0) ∨ k = (577,495,15,0) ∨ k = (577,500,1,0) ∨ k = (577,516,0,0) ∨ k = (577,516,1,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0577.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P577L448S3O0.box = b := Option.some.inj (sourceP577L448S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0005.rowP577L448S3O0 p w inside
  · subst k
    have same : P577L448S5O0.box = b := Option.some.inj (sourceP577L448S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0005.rowP577L448S5O0 p w inside
  · subst k
    have same : P577L448S7O0.box = b := Option.some.inj (sourceP577L448S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0005.rowP577L448S7O0 p w inside
  · subst k
    have same : P577L454S0O0.box = b := Option.some.inj (sourceP577L454S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0005.rowP577L454S0O0 p w inside
  · subst k
    have same : P577L457S1O0.box = b := Option.some.inj (sourceP577L457S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0005.rowP577L457S1O0 p w inside
  · subst k
    have same : P577L471S0O0.box = b := Option.some.inj (sourceP577L471S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0005.rowP577L471S0O0 p w inside
  · subst k
    have same : P577L495S2O0.box = b := Option.some.inj (sourceP577L495S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0005.rowP577L495S2O0 p w inside
  · subst k
    have same : P577L495S3O0.box = b := Option.some.inj (sourceP577L495S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0005.rowP577L495S3O0 p w inside
  · subst k
    have same : P577L495S4O0.box = b := Option.some.inj (sourceP577L495S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0005.rowP577L495S4O0 p w inside
  · subst k
    have same : P577L495S5O0.box = b := Option.some.inj (sourceP577L495S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0005.rowP577L495S5O0 p w inside
  · subst k
    have same : P577L495S6O0.box = b := Option.some.inj (sourceP577L495S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0005.rowP577L495S6O0 p w inside
  · subst k
    have same : P577L495S14O0.box = b := Option.some.inj (sourceP577L495S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0005.rowP577L495S14O0 p w inside
  · subst k
    have same : P577L495S15O0.box = b := Option.some.inj (sourceP577L495S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0005.rowP577L495S15O0 p w inside
  · subst k
    have same : P577L500S1O0.box = b := Option.some.inj (sourceP577L500S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0005.rowP577L500S1O0 p w inside
  · subst k
    have same : P577L516S0O0.box = b := Option.some.inj (sourceP577L516S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0005.rowP577L516S0O0 p w inside
  · subst k
    have same : P577L516S1O0.box = b := Option.some.inj (sourceP577L516S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0005.rowP577L516S1O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0577Block0005
