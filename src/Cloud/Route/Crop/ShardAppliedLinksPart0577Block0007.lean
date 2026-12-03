import Cloud.Route.Crop.AppliedLinksPart0577Block0007
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0577Block0007
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((577,555,6,0),P577L555S6O0.box),((577,555,7,0),P577L555S7O0.box),((577,555,8,0),P577L555S8O0.box),((577,555,9,0),P577L555S9O0.box),((577,564,0,0),P577L564S0O0.box),((577,564,1,0),P577L564S1O0.box),((577,571,7,0),P577L571S7O0.box),((577,571,8,0),P577L571S8O0.box),((577,571,9,0),P577L571S9O0.box),((577,571,10,0),P577L571S10O0.box),((577,571,12,0),P577L571S12O0.box),((577,575,0,0),P577L575S0O0.box),((577,575,1,0),P577L575S1O0.box),((577,575,2,0),P577L575S2O0.box),((577,575,3,0),P577L575S3O0.box),((577,576,0,0),P577L576S0O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP577L555S6O0 : source (577,555,6,0) = some P577L555S6O0.box := by decide +kernel
theorem sourceP577L555S7O0 : source (577,555,7,0) = some P577L555S7O0.box := by decide +kernel
theorem sourceP577L555S8O0 : source (577,555,8,0) = some P577L555S8O0.box := by decide +kernel
theorem sourceP577L555S9O0 : source (577,555,9,0) = some P577L555S9O0.box := by decide +kernel
theorem sourceP577L564S0O0 : source (577,564,0,0) = some P577L564S0O0.box := by decide +kernel
theorem sourceP577L564S1O0 : source (577,564,1,0) = some P577L564S1O0.box := by decide +kernel
theorem sourceP577L571S7O0 : source (577,571,7,0) = some P577L571S7O0.box := by decide +kernel
theorem sourceP577L571S8O0 : source (577,571,8,0) = some P577L571S8O0.box := by decide +kernel
theorem sourceP577L571S9O0 : source (577,571,9,0) = some P577L571S9O0.box := by decide +kernel
theorem sourceP577L571S10O0 : source (577,571,10,0) = some P577L571S10O0.box := by decide +kernel
theorem sourceP577L571S12O0 : source (577,571,12,0) = some P577L571S12O0.box := by decide +kernel
theorem sourceP577L575S0O0 : source (577,575,0,0) = some P577L575S0O0.box := by decide +kernel
theorem sourceP577L575S1O0 : source (577,575,1,0) = some P577L575S1O0.box := by decide +kernel
theorem sourceP577L575S2O0 : source (577,575,2,0) = some P577L575S2O0.box := by decide +kernel
theorem sourceP577L575S3O0 : source (577,575,3,0) = some P577L575S3O0.box := by decide +kernel
theorem sourceP577L576S0O0 : source (577,576,0,0) = some P577L576S0O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (577,555,6,0) ∨ k = (577,555,7,0) ∨ k = (577,555,8,0) ∨ k = (577,555,9,0) ∨ k = (577,564,0,0) ∨ k = (577,564,1,0) ∨ k = (577,571,7,0) ∨ k = (577,571,8,0) ∨ k = (577,571,9,0) ∨ k = (577,571,10,0) ∨ k = (577,571,12,0) ∨ k = (577,575,0,0) ∨ k = (577,575,1,0) ∨ k = (577,575,2,0) ∨ k = (577,575,3,0) ∨ k = (577,576,0,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0577.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P577L555S6O0.box = b := Option.some.inj (sourceP577L555S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0007.rowP577L555S6O0 p w inside
  · subst k
    have same : P577L555S7O0.box = b := Option.some.inj (sourceP577L555S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0007.rowP577L555S7O0 p w inside
  · subst k
    have same : P577L555S8O0.box = b := Option.some.inj (sourceP577L555S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0007.rowP577L555S8O0 p w inside
  · subst k
    have same : P577L555S9O0.box = b := Option.some.inj (sourceP577L555S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0007.rowP577L555S9O0 p w inside
  · subst k
    have same : P577L564S0O0.box = b := Option.some.inj (sourceP577L564S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0007.rowP577L564S0O0 p w inside
  · subst k
    have same : P577L564S1O0.box = b := Option.some.inj (sourceP577L564S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0007.rowP577L564S1O0 p w inside
  · subst k
    have same : P577L571S7O0.box = b := Option.some.inj (sourceP577L571S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0007.rowP577L571S7O0 p w inside
  · subst k
    have same : P577L571S8O0.box = b := Option.some.inj (sourceP577L571S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0007.rowP577L571S8O0 p w inside
  · subst k
    have same : P577L571S9O0.box = b := Option.some.inj (sourceP577L571S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0007.rowP577L571S9O0 p w inside
  · subst k
    have same : P577L571S10O0.box = b := Option.some.inj (sourceP577L571S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0007.rowP577L571S10O0 p w inside
  · subst k
    have same : P577L571S12O0.box = b := Option.some.inj (sourceP577L571S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0007.rowP577L571S12O0 p w inside
  · subst k
    have same : P577L575S0O0.box = b := Option.some.inj (sourceP577L575S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0007.rowP577L575S0O0 p w inside
  · subst k
    have same : P577L575S1O0.box = b := Option.some.inj (sourceP577L575S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0007.rowP577L575S1O0 p w inside
  · subst k
    have same : P577L575S2O0.box = b := Option.some.inj (sourceP577L575S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0007.rowP577L575S2O0 p w inside
  · subst k
    have same : P577L575S3O0.box = b := Option.some.inj (sourceP577L575S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0007.rowP577L575S3O0 p w inside
  · subst k
    have same : P577L576S0O0.box = b := Option.some.inj (sourceP577L576S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0007.rowP577L576S0O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0577Block0007
