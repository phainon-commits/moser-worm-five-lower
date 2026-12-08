import Cloud.Route.Crop.AppliedLinksPart0577Block0006
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0577Block0006
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((577,517,3,0),P577L517S3O0.box),((577,531,1,0),P577L531S1O0.box),((577,531,4,0),P577L531S4O0.box),((577,531,5,0),P577L531S5O0.box),((577,533,0,0),P577L533S0O0.box),((577,533,1,0),P577L533S1O0.box),((577,543,0,0),P577L543S0O0.box),((577,549,1,0),P577L549S1O0.box),((577,549,2,0),P577L549S2O0.box),((577,549,3,0),P577L549S3O0.box),((577,549,4,0),P577L549S4O0.box),((577,549,9,0),P577L549S9O0.box),((577,549,10,0),P577L549S10O0.box),((577,555,3,0),P577L555S3O0.box),((577,555,4,0),P577L555S4O0.box),((577,555,5,0),P577L555S5O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP577L517S3O0 : source (577,517,3,0) = some P577L517S3O0.box := by decide +kernel
theorem sourceP577L531S1O0 : source (577,531,1,0) = some P577L531S1O0.box := by decide +kernel
theorem sourceP577L531S4O0 : source (577,531,4,0) = some P577L531S4O0.box := by decide +kernel
theorem sourceP577L531S5O0 : source (577,531,5,0) = some P577L531S5O0.box := by decide +kernel
theorem sourceP577L533S0O0 : source (577,533,0,0) = some P577L533S0O0.box := by decide +kernel
theorem sourceP577L533S1O0 : source (577,533,1,0) = some P577L533S1O0.box := by decide +kernel
theorem sourceP577L543S0O0 : source (577,543,0,0) = some P577L543S0O0.box := by decide +kernel
theorem sourceP577L549S1O0 : source (577,549,1,0) = some P577L549S1O0.box := by decide +kernel
theorem sourceP577L549S2O0 : source (577,549,2,0) = some P577L549S2O0.box := by decide +kernel
theorem sourceP577L549S3O0 : source (577,549,3,0) = some P577L549S3O0.box := by decide +kernel
theorem sourceP577L549S4O0 : source (577,549,4,0) = some P577L549S4O0.box := by decide +kernel
theorem sourceP577L549S9O0 : source (577,549,9,0) = some P577L549S9O0.box := by decide +kernel
theorem sourceP577L549S10O0 : source (577,549,10,0) = some P577L549S10O0.box := by decide +kernel
theorem sourceP577L555S3O0 : source (577,555,3,0) = some P577L555S3O0.box := by decide +kernel
theorem sourceP577L555S4O0 : source (577,555,4,0) = some P577L555S4O0.box := by decide +kernel
theorem sourceP577L555S5O0 : source (577,555,5,0) = some P577L555S5O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (577,517,3,0) ∨ k = (577,531,1,0) ∨ k = (577,531,4,0) ∨ k = (577,531,5,0) ∨ k = (577,533,0,0) ∨ k = (577,533,1,0) ∨ k = (577,543,0,0) ∨ k = (577,549,1,0) ∨ k = (577,549,2,0) ∨ k = (577,549,3,0) ∨ k = (577,549,4,0) ∨ k = (577,549,9,0) ∨ k = (577,549,10,0) ∨ k = (577,555,3,0) ∨ k = (577,555,4,0) ∨ k = (577,555,5,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0577.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P577L517S3O0.box = b := Option.some.inj (sourceP577L517S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0006.rowP577L517S3O0 p w inside
  · subst k
    have same : P577L531S1O0.box = b := Option.some.inj (sourceP577L531S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0006.rowP577L531S1O0 p w inside
  · subst k
    have same : P577L531S4O0.box = b := Option.some.inj (sourceP577L531S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0006.rowP577L531S4O0 p w inside
  · subst k
    have same : P577L531S5O0.box = b := Option.some.inj (sourceP577L531S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0006.rowP577L531S5O0 p w inside
  · subst k
    have same : P577L533S0O0.box = b := Option.some.inj (sourceP577L533S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0006.rowP577L533S0O0 p w inside
  · subst k
    have same : P577L533S1O0.box = b := Option.some.inj (sourceP577L533S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0006.rowP577L533S1O0 p w inside
  · subst k
    have same : P577L543S0O0.box = b := Option.some.inj (sourceP577L543S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0006.rowP577L543S0O0 p w inside
  · subst k
    have same : P577L549S1O0.box = b := Option.some.inj (sourceP577L549S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0006.rowP577L549S1O0 p w inside
  · subst k
    have same : P577L549S2O0.box = b := Option.some.inj (sourceP577L549S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0006.rowP577L549S2O0 p w inside
  · subst k
    have same : P577L549S3O0.box = b := Option.some.inj (sourceP577L549S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0006.rowP577L549S3O0 p w inside
  · subst k
    have same : P577L549S4O0.box = b := Option.some.inj (sourceP577L549S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0006.rowP577L549S4O0 p w inside
  · subst k
    have same : P577L549S9O0.box = b := Option.some.inj (sourceP577L549S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0006.rowP577L549S9O0 p w inside
  · subst k
    have same : P577L549S10O0.box = b := Option.some.inj (sourceP577L549S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0006.rowP577L549S10O0 p w inside
  · subst k
    have same : P577L555S3O0.box = b := Option.some.inj (sourceP577L555S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0006.rowP577L555S3O0 p w inside
  · subst k
    have same : P577L555S4O0.box = b := Option.some.inj (sourceP577L555S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0006.rowP577L555S4O0 p w inside
  · subst k
    have same : P577L555S5O0.box = b := Option.some.inj (sourceP577L555S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0006.rowP577L555S5O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0577Block0006
