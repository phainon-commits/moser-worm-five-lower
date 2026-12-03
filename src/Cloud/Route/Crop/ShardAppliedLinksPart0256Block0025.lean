import Cloud.Route.Crop.AppliedLinksPart0256Block0025
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0256Block0025
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((256,9137,1,0),P256L9137S1O0.box),((256,9137,3,0),P256L9137S3O0.box),((256,9204,0,0),P256L9204S0O0.box),((256,9204,2,0),P256L9204S2O0.box),((256,9204,3,0),P256L9204S3O0.box),((256,9211,0,0),P256L9211S0O0.box),((256,9211,1,0),P256L9211S1O0.box),((256,9536,1,0),P256L9536S1O0.box),((256,9536,2,0),P256L9536S2O0.box),((256,9955,0,0),P256L9955S0O0.box),((256,10227,0,0),P256L10227S0O0.box),((256,10227,1,0),P256L10227S1O0.box),((256,10227,2,0),P256L10227S2O0.box),((256,10227,3,0),P256L10227S3O0.box),((256,10227,4,0),P256L10227S4O0.box),((256,10227,5,0),P256L10227S5O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP256L9137S1O0 : source (256,9137,1,0) = some P256L9137S1O0.box := by decide +kernel
theorem sourceP256L9137S3O0 : source (256,9137,3,0) = some P256L9137S3O0.box := by decide +kernel
theorem sourceP256L9204S0O0 : source (256,9204,0,0) = some P256L9204S0O0.box := by decide +kernel
theorem sourceP256L9204S2O0 : source (256,9204,2,0) = some P256L9204S2O0.box := by decide +kernel
theorem sourceP256L9204S3O0 : source (256,9204,3,0) = some P256L9204S3O0.box := by decide +kernel
theorem sourceP256L9211S0O0 : source (256,9211,0,0) = some P256L9211S0O0.box := by decide +kernel
theorem sourceP256L9211S1O0 : source (256,9211,1,0) = some P256L9211S1O0.box := by decide +kernel
theorem sourceP256L9536S1O0 : source (256,9536,1,0) = some P256L9536S1O0.box := by decide +kernel
theorem sourceP256L9536S2O0 : source (256,9536,2,0) = some P256L9536S2O0.box := by decide +kernel
theorem sourceP256L9955S0O0 : source (256,9955,0,0) = some P256L9955S0O0.box := by decide +kernel
theorem sourceP256L10227S0O0 : source (256,10227,0,0) = some P256L10227S0O0.box := by decide +kernel
theorem sourceP256L10227S1O0 : source (256,10227,1,0) = some P256L10227S1O0.box := by decide +kernel
theorem sourceP256L10227S2O0 : source (256,10227,2,0) = some P256L10227S2O0.box := by decide +kernel
theorem sourceP256L10227S3O0 : source (256,10227,3,0) = some P256L10227S3O0.box := by decide +kernel
theorem sourceP256L10227S4O0 : source (256,10227,4,0) = some P256L10227S4O0.box := by decide +kernel
theorem sourceP256L10227S5O0 : source (256,10227,5,0) = some P256L10227S5O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (256,9137,1,0) ∨ k = (256,9137,3,0) ∨ k = (256,9204,0,0) ∨ k = (256,9204,2,0) ∨ k = (256,9204,3,0) ∨ k = (256,9211,0,0) ∨ k = (256,9211,1,0) ∨ k = (256,9536,1,0) ∨ k = (256,9536,2,0) ∨ k = (256,9955,0,0) ∨ k = (256,10227,0,0) ∨ k = (256,10227,1,0) ∨ k = (256,10227,2,0) ∨ k = (256,10227,3,0) ∨ k = (256,10227,4,0) ∨ k = (256,10227,5,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0256.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P256L9137S1O0.box = b := Option.some.inj (sourceP256L9137S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0025.rowP256L9137S1O0 p w inside
  · subst k
    have same : P256L9137S3O0.box = b := Option.some.inj (sourceP256L9137S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0025.rowP256L9137S3O0 p w inside
  · subst k
    have same : P256L9204S0O0.box = b := Option.some.inj (sourceP256L9204S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0025.rowP256L9204S0O0 p w inside
  · subst k
    have same : P256L9204S2O0.box = b := Option.some.inj (sourceP256L9204S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0025.rowP256L9204S2O0 p w inside
  · subst k
    have same : P256L9204S3O0.box = b := Option.some.inj (sourceP256L9204S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0025.rowP256L9204S3O0 p w inside
  · subst k
    have same : P256L9211S0O0.box = b := Option.some.inj (sourceP256L9211S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0025.rowP256L9211S0O0 p w inside
  · subst k
    have same : P256L9211S1O0.box = b := Option.some.inj (sourceP256L9211S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0025.rowP256L9211S1O0 p w inside
  · subst k
    have same : P256L9536S1O0.box = b := Option.some.inj (sourceP256L9536S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0025.rowP256L9536S1O0 p w inside
  · subst k
    have same : P256L9536S2O0.box = b := Option.some.inj (sourceP256L9536S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0025.rowP256L9536S2O0 p w inside
  · subst k
    have same : P256L9955S0O0.box = b := Option.some.inj (sourceP256L9955S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0025.rowP256L9955S0O0 p w inside
  · subst k
    have same : P256L10227S0O0.box = b := Option.some.inj (sourceP256L10227S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0025.rowP256L10227S0O0 p w inside
  · subst k
    have same : P256L10227S1O0.box = b := Option.some.inj (sourceP256L10227S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0025.rowP256L10227S1O0 p w inside
  · subst k
    have same : P256L10227S2O0.box = b := Option.some.inj (sourceP256L10227S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0025.rowP256L10227S2O0 p w inside
  · subst k
    have same : P256L10227S3O0.box = b := Option.some.inj (sourceP256L10227S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0025.rowP256L10227S3O0 p w inside
  · subst k
    have same : P256L10227S4O0.box = b := Option.some.inj (sourceP256L10227S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0025.rowP256L10227S4O0 p w inside
  · subst k
    have same : P256L10227S5O0.box = b := Option.some.inj (sourceP256L10227S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0025.rowP256L10227S5O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0256Block0025
