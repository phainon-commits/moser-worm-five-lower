import Cloud.Route.Crop.AppliedLinksPart0256Block0006
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0256Block0006
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((256,5635,4,0),P256L5635S4O0.box),((256,5635,5,0),P256L5635S5O0.box),((256,5645,2,0),P256L5645S2O0.box),((256,5645,5,0),P256L5645S5O0.box),((256,5725,0,0),P256L5725S0O0.box),((256,5725,1,0),P256L5725S1O0.box),((256,5725,2,0),P256L5725S2O0.box),((256,5747,0,0),P256L5747S0O0.box),((256,5747,1,0),P256L5747S1O0.box),((256,5756,0,0),P256L5756S0O0.box),((256,5756,1,0),P256L5756S1O0.box),((256,5756,4,0),P256L5756S4O0.box),((256,5762,0,0),P256L5762S0O0.box),((256,5762,1,0),P256L5762S1O0.box),((256,5762,2,0),P256L5762S2O0.box),((256,5762,3,0),P256L5762S3O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP256L5635S4O0 : source (256,5635,4,0) = some P256L5635S4O0.box := by decide +kernel
theorem sourceP256L5635S5O0 : source (256,5635,5,0) = some P256L5635S5O0.box := by decide +kernel
theorem sourceP256L5645S2O0 : source (256,5645,2,0) = some P256L5645S2O0.box := by decide +kernel
theorem sourceP256L5645S5O0 : source (256,5645,5,0) = some P256L5645S5O0.box := by decide +kernel
theorem sourceP256L5725S0O0 : source (256,5725,0,0) = some P256L5725S0O0.box := by decide +kernel
theorem sourceP256L5725S1O0 : source (256,5725,1,0) = some P256L5725S1O0.box := by decide +kernel
theorem sourceP256L5725S2O0 : source (256,5725,2,0) = some P256L5725S2O0.box := by decide +kernel
theorem sourceP256L5747S0O0 : source (256,5747,0,0) = some P256L5747S0O0.box := by decide +kernel
theorem sourceP256L5747S1O0 : source (256,5747,1,0) = some P256L5747S1O0.box := by decide +kernel
theorem sourceP256L5756S0O0 : source (256,5756,0,0) = some P256L5756S0O0.box := by decide +kernel
theorem sourceP256L5756S1O0 : source (256,5756,1,0) = some P256L5756S1O0.box := by decide +kernel
theorem sourceP256L5756S4O0 : source (256,5756,4,0) = some P256L5756S4O0.box := by decide +kernel
theorem sourceP256L5762S0O0 : source (256,5762,0,0) = some P256L5762S0O0.box := by decide +kernel
theorem sourceP256L5762S1O0 : source (256,5762,1,0) = some P256L5762S1O0.box := by decide +kernel
theorem sourceP256L5762S2O0 : source (256,5762,2,0) = some P256L5762S2O0.box := by decide +kernel
theorem sourceP256L5762S3O0 : source (256,5762,3,0) = some P256L5762S3O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (256,5635,4,0) ∨ k = (256,5635,5,0) ∨ k = (256,5645,2,0) ∨ k = (256,5645,5,0) ∨ k = (256,5725,0,0) ∨ k = (256,5725,1,0) ∨ k = (256,5725,2,0) ∨ k = (256,5747,0,0) ∨ k = (256,5747,1,0) ∨ k = (256,5756,0,0) ∨ k = (256,5756,1,0) ∨ k = (256,5756,4,0) ∨ k = (256,5762,0,0) ∨ k = (256,5762,1,0) ∨ k = (256,5762,2,0) ∨ k = (256,5762,3,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0256.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P256L5635S4O0.box = b := Option.some.inj (sourceP256L5635S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0006.rowP256L5635S4O0 p w inside
  · subst k
    have same : P256L5635S5O0.box = b := Option.some.inj (sourceP256L5635S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0006.rowP256L5635S5O0 p w inside
  · subst k
    have same : P256L5645S2O0.box = b := Option.some.inj (sourceP256L5645S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0006.rowP256L5645S2O0 p w inside
  · subst k
    have same : P256L5645S5O0.box = b := Option.some.inj (sourceP256L5645S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0006.rowP256L5645S5O0 p w inside
  · subst k
    have same : P256L5725S0O0.box = b := Option.some.inj (sourceP256L5725S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0006.rowP256L5725S0O0 p w inside
  · subst k
    have same : P256L5725S1O0.box = b := Option.some.inj (sourceP256L5725S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0006.rowP256L5725S1O0 p w inside
  · subst k
    have same : P256L5725S2O0.box = b := Option.some.inj (sourceP256L5725S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0006.rowP256L5725S2O0 p w inside
  · subst k
    have same : P256L5747S0O0.box = b := Option.some.inj (sourceP256L5747S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0006.rowP256L5747S0O0 p w inside
  · subst k
    have same : P256L5747S1O0.box = b := Option.some.inj (sourceP256L5747S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0006.rowP256L5747S1O0 p w inside
  · subst k
    have same : P256L5756S0O0.box = b := Option.some.inj (sourceP256L5756S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0006.rowP256L5756S0O0 p w inside
  · subst k
    have same : P256L5756S1O0.box = b := Option.some.inj (sourceP256L5756S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0006.rowP256L5756S1O0 p w inside
  · subst k
    have same : P256L5756S4O0.box = b := Option.some.inj (sourceP256L5756S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0006.rowP256L5756S4O0 p w inside
  · subst k
    have same : P256L5762S0O0.box = b := Option.some.inj (sourceP256L5762S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0006.rowP256L5762S0O0 p w inside
  · subst k
    have same : P256L5762S1O0.box = b := Option.some.inj (sourceP256L5762S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0006.rowP256L5762S1O0 p w inside
  · subst k
    have same : P256L5762S2O0.box = b := Option.some.inj (sourceP256L5762S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0006.rowP256L5762S2O0 p w inside
  · subst k
    have same : P256L5762S3O0.box = b := Option.some.inj (sourceP256L5762S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0006.rowP256L5762S3O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0256Block0006
