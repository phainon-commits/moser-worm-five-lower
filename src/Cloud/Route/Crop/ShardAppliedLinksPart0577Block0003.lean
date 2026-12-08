import Cloud.Route.Crop.AppliedLinksPart0577Block0003
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0577Block0003
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((577,407,0,0),P577L407S0O0.box),((577,407,1,0),P577L407S1O0.box),((577,408,0,0),P577L408S0O0.box),((577,415,0,0),P577L415S0O0.box),((577,416,1,0),P577L416S1O0.box),((577,419,0,0),P577L419S0O0.box),((577,419,1,0),P577L419S1O0.box),((577,419,2,0),P577L419S2O0.box),((577,422,2,0),P577L422S2O0.box),((577,422,5,0),P577L422S5O0.box),((577,422,8,0),P577L422S8O0.box),((577,428,0,0),P577L428S0O0.box),((577,428,1,0),P577L428S1O0.box),((577,431,2,0),P577L431S2O0.box),((577,432,3,0),P577L432S3O0.box),((577,434,2,0),P577L434S2O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP577L407S0O0 : source (577,407,0,0) = some P577L407S0O0.box := by decide +kernel
theorem sourceP577L407S1O0 : source (577,407,1,0) = some P577L407S1O0.box := by decide +kernel
theorem sourceP577L408S0O0 : source (577,408,0,0) = some P577L408S0O0.box := by decide +kernel
theorem sourceP577L415S0O0 : source (577,415,0,0) = some P577L415S0O0.box := by decide +kernel
theorem sourceP577L416S1O0 : source (577,416,1,0) = some P577L416S1O0.box := by decide +kernel
theorem sourceP577L419S0O0 : source (577,419,0,0) = some P577L419S0O0.box := by decide +kernel
theorem sourceP577L419S1O0 : source (577,419,1,0) = some P577L419S1O0.box := by decide +kernel
theorem sourceP577L419S2O0 : source (577,419,2,0) = some P577L419S2O0.box := by decide +kernel
theorem sourceP577L422S2O0 : source (577,422,2,0) = some P577L422S2O0.box := by decide +kernel
theorem sourceP577L422S5O0 : source (577,422,5,0) = some P577L422S5O0.box := by decide +kernel
theorem sourceP577L422S8O0 : source (577,422,8,0) = some P577L422S8O0.box := by decide +kernel
theorem sourceP577L428S0O0 : source (577,428,0,0) = some P577L428S0O0.box := by decide +kernel
theorem sourceP577L428S1O0 : source (577,428,1,0) = some P577L428S1O0.box := by decide +kernel
theorem sourceP577L431S2O0 : source (577,431,2,0) = some P577L431S2O0.box := by decide +kernel
theorem sourceP577L432S3O0 : source (577,432,3,0) = some P577L432S3O0.box := by decide +kernel
theorem sourceP577L434S2O0 : source (577,434,2,0) = some P577L434S2O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (577,407,0,0) ∨ k = (577,407,1,0) ∨ k = (577,408,0,0) ∨ k = (577,415,0,0) ∨ k = (577,416,1,0) ∨ k = (577,419,0,0) ∨ k = (577,419,1,0) ∨ k = (577,419,2,0) ∨ k = (577,422,2,0) ∨ k = (577,422,5,0) ∨ k = (577,422,8,0) ∨ k = (577,428,0,0) ∨ k = (577,428,1,0) ∨ k = (577,431,2,0) ∨ k = (577,432,3,0) ∨ k = (577,434,2,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0577.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P577L407S0O0.box = b := Option.some.inj (sourceP577L407S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0003.rowP577L407S0O0 p w inside
  · subst k
    have same : P577L407S1O0.box = b := Option.some.inj (sourceP577L407S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0003.rowP577L407S1O0 p w inside
  · subst k
    have same : P577L408S0O0.box = b := Option.some.inj (sourceP577L408S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0003.rowP577L408S0O0 p w inside
  · subst k
    have same : P577L415S0O0.box = b := Option.some.inj (sourceP577L415S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0003.rowP577L415S0O0 p w inside
  · subst k
    have same : P577L416S1O0.box = b := Option.some.inj (sourceP577L416S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0003.rowP577L416S1O0 p w inside
  · subst k
    have same : P577L419S0O0.box = b := Option.some.inj (sourceP577L419S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0003.rowP577L419S0O0 p w inside
  · subst k
    have same : P577L419S1O0.box = b := Option.some.inj (sourceP577L419S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0003.rowP577L419S1O0 p w inside
  · subst k
    have same : P577L419S2O0.box = b := Option.some.inj (sourceP577L419S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0003.rowP577L419S2O0 p w inside
  · subst k
    have same : P577L422S2O0.box = b := Option.some.inj (sourceP577L422S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0003.rowP577L422S2O0 p w inside
  · subst k
    have same : P577L422S5O0.box = b := Option.some.inj (sourceP577L422S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0003.rowP577L422S5O0 p w inside
  · subst k
    have same : P577L422S8O0.box = b := Option.some.inj (sourceP577L422S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0003.rowP577L422S8O0 p w inside
  · subst k
    have same : P577L428S0O0.box = b := Option.some.inj (sourceP577L428S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0003.rowP577L428S0O0 p w inside
  · subst k
    have same : P577L428S1O0.box = b := Option.some.inj (sourceP577L428S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0003.rowP577L428S1O0 p w inside
  · subst k
    have same : P577L431S2O0.box = b := Option.some.inj (sourceP577L431S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0003.rowP577L431S2O0 p w inside
  · subst k
    have same : P577L432S3O0.box = b := Option.some.inj (sourceP577L432S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0003.rowP577L432S3O0 p w inside
  · subst k
    have same : P577L434S2O0.box = b := Option.some.inj (sourceP577L434S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0003.rowP577L434S2O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0577Block0003
