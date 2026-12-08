import Cloud.Route.Crop.AppliedLinksPart0577Block0015
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0577Block0015
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((577,861,8,0),P577L861S8O0.box),((577,861,9,0),P577L861S9O0.box),((577,862,0,0),P577L862S0O0.box),((577,862,1,0),P577L862S1O0.box),((577,862,2,0),P577L862S2O0.box),((577,862,3,0),P577L862S3O0.box),((577,862,4,0),P577L862S4O0.box),((577,862,5,0),P577L862S5O0.box),((577,862,6,0),P577L862S6O0.box),((577,863,0,0),P577L863S0O0.box),((577,863,1,0),P577L863S1O0.box),((577,863,2,0),P577L863S2O0.box),((577,863,3,0),P577L863S3O0.box),((577,863,4,0),P577L863S4O0.box),((577,863,5,0),P577L863S5O0.box),((577,863,6,0),P577L863S6O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP577L861S8O0 : source (577,861,8,0) = some P577L861S8O0.box := by decide +kernel
theorem sourceP577L861S9O0 : source (577,861,9,0) = some P577L861S9O0.box := by decide +kernel
theorem sourceP577L862S0O0 : source (577,862,0,0) = some P577L862S0O0.box := by decide +kernel
theorem sourceP577L862S1O0 : source (577,862,1,0) = some P577L862S1O0.box := by decide +kernel
theorem sourceP577L862S2O0 : source (577,862,2,0) = some P577L862S2O0.box := by decide +kernel
theorem sourceP577L862S3O0 : source (577,862,3,0) = some P577L862S3O0.box := by decide +kernel
theorem sourceP577L862S4O0 : source (577,862,4,0) = some P577L862S4O0.box := by decide +kernel
theorem sourceP577L862S5O0 : source (577,862,5,0) = some P577L862S5O0.box := by decide +kernel
theorem sourceP577L862S6O0 : source (577,862,6,0) = some P577L862S6O0.box := by decide +kernel
theorem sourceP577L863S0O0 : source (577,863,0,0) = some P577L863S0O0.box := by decide +kernel
theorem sourceP577L863S1O0 : source (577,863,1,0) = some P577L863S1O0.box := by decide +kernel
theorem sourceP577L863S2O0 : source (577,863,2,0) = some P577L863S2O0.box := by decide +kernel
theorem sourceP577L863S3O0 : source (577,863,3,0) = some P577L863S3O0.box := by decide +kernel
theorem sourceP577L863S4O0 : source (577,863,4,0) = some P577L863S4O0.box := by decide +kernel
theorem sourceP577L863S5O0 : source (577,863,5,0) = some P577L863S5O0.box := by decide +kernel
theorem sourceP577L863S6O0 : source (577,863,6,0) = some P577L863S6O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (577,861,8,0) ∨ k = (577,861,9,0) ∨ k = (577,862,0,0) ∨ k = (577,862,1,0) ∨ k = (577,862,2,0) ∨ k = (577,862,3,0) ∨ k = (577,862,4,0) ∨ k = (577,862,5,0) ∨ k = (577,862,6,0) ∨ k = (577,863,0,0) ∨ k = (577,863,1,0) ∨ k = (577,863,2,0) ∨ k = (577,863,3,0) ∨ k = (577,863,4,0) ∨ k = (577,863,5,0) ∨ k = (577,863,6,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0577.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P577L861S8O0.box = b := Option.some.inj (sourceP577L861S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0015.rowP577L861S8O0 p w inside
  · subst k
    have same : P577L861S9O0.box = b := Option.some.inj (sourceP577L861S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0015.rowP577L861S9O0 p w inside
  · subst k
    have same : P577L862S0O0.box = b := Option.some.inj (sourceP577L862S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0015.rowP577L862S0O0 p w inside
  · subst k
    have same : P577L862S1O0.box = b := Option.some.inj (sourceP577L862S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0015.rowP577L862S1O0 p w inside
  · subst k
    have same : P577L862S2O0.box = b := Option.some.inj (sourceP577L862S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0015.rowP577L862S2O0 p w inside
  · subst k
    have same : P577L862S3O0.box = b := Option.some.inj (sourceP577L862S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0015.rowP577L862S3O0 p w inside
  · subst k
    have same : P577L862S4O0.box = b := Option.some.inj (sourceP577L862S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0015.rowP577L862S4O0 p w inside
  · subst k
    have same : P577L862S5O0.box = b := Option.some.inj (sourceP577L862S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0015.rowP577L862S5O0 p w inside
  · subst k
    have same : P577L862S6O0.box = b := Option.some.inj (sourceP577L862S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0015.rowP577L862S6O0 p w inside
  · subst k
    have same : P577L863S0O0.box = b := Option.some.inj (sourceP577L863S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0015.rowP577L863S0O0 p w inside
  · subst k
    have same : P577L863S1O0.box = b := Option.some.inj (sourceP577L863S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0015.rowP577L863S1O0 p w inside
  · subst k
    have same : P577L863S2O0.box = b := Option.some.inj (sourceP577L863S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0015.rowP577L863S2O0 p w inside
  · subst k
    have same : P577L863S3O0.box = b := Option.some.inj (sourceP577L863S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0015.rowP577L863S3O0 p w inside
  · subst k
    have same : P577L863S4O0.box = b := Option.some.inj (sourceP577L863S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0015.rowP577L863S4O0 p w inside
  · subst k
    have same : P577L863S5O0.box = b := Option.some.inj (sourceP577L863S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0015.rowP577L863S5O0 p w inside
  · subst k
    have same : P577L863S6O0.box = b := Option.some.inj (sourceP577L863S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0015.rowP577L863S6O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0577Block0015
