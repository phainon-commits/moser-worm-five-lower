import Cloud.Route.Crop.AppliedLinksPart0577Block0001
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0577Block0001
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((577,344,1,0),P577L344S1O0.box),((577,344,2,0),P577L344S2O0.box),((577,344,3,0),P577L344S3O0.box),((577,344,4,0),P577L344S4O0.box),((577,346,0,0),P577L346S0O0.box),((577,346,2,0),P577L346S2O0.box),((577,347,1,0),P577L347S1O0.box),((577,347,2,0),P577L347S2O0.box),((577,347,3,0),P577L347S3O0.box),((577,350,7,0),P577L350S7O0.box),((577,350,8,0),P577L350S8O0.box),((577,350,9,0),P577L350S9O0.box),((577,354,1,0),P577L354S1O0.box),((577,354,2,0),P577L354S2O0.box),((577,354,4,0),P577L354S4O0.box),((577,354,6,0),P577L354S6O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP577L344S1O0 : source (577,344,1,0) = some P577L344S1O0.box := by decide +kernel
theorem sourceP577L344S2O0 : source (577,344,2,0) = some P577L344S2O0.box := by decide +kernel
theorem sourceP577L344S3O0 : source (577,344,3,0) = some P577L344S3O0.box := by decide +kernel
theorem sourceP577L344S4O0 : source (577,344,4,0) = some P577L344S4O0.box := by decide +kernel
theorem sourceP577L346S0O0 : source (577,346,0,0) = some P577L346S0O0.box := by decide +kernel
theorem sourceP577L346S2O0 : source (577,346,2,0) = some P577L346S2O0.box := by decide +kernel
theorem sourceP577L347S1O0 : source (577,347,1,0) = some P577L347S1O0.box := by decide +kernel
theorem sourceP577L347S2O0 : source (577,347,2,0) = some P577L347S2O0.box := by decide +kernel
theorem sourceP577L347S3O0 : source (577,347,3,0) = some P577L347S3O0.box := by decide +kernel
theorem sourceP577L350S7O0 : source (577,350,7,0) = some P577L350S7O0.box := by decide +kernel
theorem sourceP577L350S8O0 : source (577,350,8,0) = some P577L350S8O0.box := by decide +kernel
theorem sourceP577L350S9O0 : source (577,350,9,0) = some P577L350S9O0.box := by decide +kernel
theorem sourceP577L354S1O0 : source (577,354,1,0) = some P577L354S1O0.box := by decide +kernel
theorem sourceP577L354S2O0 : source (577,354,2,0) = some P577L354S2O0.box := by decide +kernel
theorem sourceP577L354S4O0 : source (577,354,4,0) = some P577L354S4O0.box := by decide +kernel
theorem sourceP577L354S6O0 : source (577,354,6,0) = some P577L354S6O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (577,344,1,0) ∨ k = (577,344,2,0) ∨ k = (577,344,3,0) ∨ k = (577,344,4,0) ∨ k = (577,346,0,0) ∨ k = (577,346,2,0) ∨ k = (577,347,1,0) ∨ k = (577,347,2,0) ∨ k = (577,347,3,0) ∨ k = (577,350,7,0) ∨ k = (577,350,8,0) ∨ k = (577,350,9,0) ∨ k = (577,354,1,0) ∨ k = (577,354,2,0) ∨ k = (577,354,4,0) ∨ k = (577,354,6,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0577.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P577L344S1O0.box = b := Option.some.inj (sourceP577L344S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0001.rowP577L344S1O0 p w inside
  · subst k
    have same : P577L344S2O0.box = b := Option.some.inj (sourceP577L344S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0001.rowP577L344S2O0 p w inside
  · subst k
    have same : P577L344S3O0.box = b := Option.some.inj (sourceP577L344S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0001.rowP577L344S3O0 p w inside
  · subst k
    have same : P577L344S4O0.box = b := Option.some.inj (sourceP577L344S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0001.rowP577L344S4O0 p w inside
  · subst k
    have same : P577L346S0O0.box = b := Option.some.inj (sourceP577L346S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0001.rowP577L346S0O0 p w inside
  · subst k
    have same : P577L346S2O0.box = b := Option.some.inj (sourceP577L346S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0001.rowP577L346S2O0 p w inside
  · subst k
    have same : P577L347S1O0.box = b := Option.some.inj (sourceP577L347S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0001.rowP577L347S1O0 p w inside
  · subst k
    have same : P577L347S2O0.box = b := Option.some.inj (sourceP577L347S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0001.rowP577L347S2O0 p w inside
  · subst k
    have same : P577L347S3O0.box = b := Option.some.inj (sourceP577L347S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0001.rowP577L347S3O0 p w inside
  · subst k
    have same : P577L350S7O0.box = b := Option.some.inj (sourceP577L350S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0001.rowP577L350S7O0 p w inside
  · subst k
    have same : P577L350S8O0.box = b := Option.some.inj (sourceP577L350S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0001.rowP577L350S8O0 p w inside
  · subst k
    have same : P577L350S9O0.box = b := Option.some.inj (sourceP577L350S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0001.rowP577L350S9O0 p w inside
  · subst k
    have same : P577L354S1O0.box = b := Option.some.inj (sourceP577L354S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0001.rowP577L354S1O0 p w inside
  · subst k
    have same : P577L354S2O0.box = b := Option.some.inj (sourceP577L354S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0001.rowP577L354S2O0 p w inside
  · subst k
    have same : P577L354S4O0.box = b := Option.some.inj (sourceP577L354S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0001.rowP577L354S4O0 p w inside
  · subst k
    have same : P577L354S6O0.box = b := Option.some.inj (sourceP577L354S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0001.rowP577L354S6O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0577Block0001
