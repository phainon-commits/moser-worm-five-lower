import Cloud.Route.Crop.AppliedLinksPart0256Block0035
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0256Block0035
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((256,12087,2,0),P256L12087S2O0.box),((256,12112,0,0),P256L12112S0O0.box),((256,12112,1,0),P256L12112S1O0.box),((256,12112,2,0),P256L12112S2O0.box),((256,12112,3,0),P256L12112S3O0.box),((256,12112,6,0),P256L12112S6O0.box),((256,12112,7,0),P256L12112S7O0.box),((256,12121,0,0),P256L12121S0O0.box),((256,12121,2,0),P256L12121S2O0.box),((256,12121,4,0),P256L12121S4O0.box),((256,12121,5,0),P256L12121S5O0.box),((256,12121,6,0),P256L12121S6O0.box),((256,12121,7,0),P256L12121S7O0.box),((256,12121,8,0),P256L12121S8O0.box),((256,12289,0,0),P256L12289S0O0.box),((256,12289,1,0),P256L12289S1O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP256L12087S2O0 : source (256,12087,2,0) = some P256L12087S2O0.box := by decide +kernel
theorem sourceP256L12112S0O0 : source (256,12112,0,0) = some P256L12112S0O0.box := by decide +kernel
theorem sourceP256L12112S1O0 : source (256,12112,1,0) = some P256L12112S1O0.box := by decide +kernel
theorem sourceP256L12112S2O0 : source (256,12112,2,0) = some P256L12112S2O0.box := by decide +kernel
theorem sourceP256L12112S3O0 : source (256,12112,3,0) = some P256L12112S3O0.box := by decide +kernel
theorem sourceP256L12112S6O0 : source (256,12112,6,0) = some P256L12112S6O0.box := by decide +kernel
theorem sourceP256L12112S7O0 : source (256,12112,7,0) = some P256L12112S7O0.box := by decide +kernel
theorem sourceP256L12121S0O0 : source (256,12121,0,0) = some P256L12121S0O0.box := by decide +kernel
theorem sourceP256L12121S2O0 : source (256,12121,2,0) = some P256L12121S2O0.box := by decide +kernel
theorem sourceP256L12121S4O0 : source (256,12121,4,0) = some P256L12121S4O0.box := by decide +kernel
theorem sourceP256L12121S5O0 : source (256,12121,5,0) = some P256L12121S5O0.box := by decide +kernel
theorem sourceP256L12121S6O0 : source (256,12121,6,0) = some P256L12121S6O0.box := by decide +kernel
theorem sourceP256L12121S7O0 : source (256,12121,7,0) = some P256L12121S7O0.box := by decide +kernel
theorem sourceP256L12121S8O0 : source (256,12121,8,0) = some P256L12121S8O0.box := by decide +kernel
theorem sourceP256L12289S0O0 : source (256,12289,0,0) = some P256L12289S0O0.box := by decide +kernel
theorem sourceP256L12289S1O0 : source (256,12289,1,0) = some P256L12289S1O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (256,12087,2,0) ∨ k = (256,12112,0,0) ∨ k = (256,12112,1,0) ∨ k = (256,12112,2,0) ∨ k = (256,12112,3,0) ∨ k = (256,12112,6,0) ∨ k = (256,12112,7,0) ∨ k = (256,12121,0,0) ∨ k = (256,12121,2,0) ∨ k = (256,12121,4,0) ∨ k = (256,12121,5,0) ∨ k = (256,12121,6,0) ∨ k = (256,12121,7,0) ∨ k = (256,12121,8,0) ∨ k = (256,12289,0,0) ∨ k = (256,12289,1,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0256.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P256L12087S2O0.box = b := Option.some.inj (sourceP256L12087S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0035.rowP256L12087S2O0 p w inside
  · subst k
    have same : P256L12112S0O0.box = b := Option.some.inj (sourceP256L12112S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0035.rowP256L12112S0O0 p w inside
  · subst k
    have same : P256L12112S1O0.box = b := Option.some.inj (sourceP256L12112S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0035.rowP256L12112S1O0 p w inside
  · subst k
    have same : P256L12112S2O0.box = b := Option.some.inj (sourceP256L12112S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0035.rowP256L12112S2O0 p w inside
  · subst k
    have same : P256L12112S3O0.box = b := Option.some.inj (sourceP256L12112S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0035.rowP256L12112S3O0 p w inside
  · subst k
    have same : P256L12112S6O0.box = b := Option.some.inj (sourceP256L12112S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0035.rowP256L12112S6O0 p w inside
  · subst k
    have same : P256L12112S7O0.box = b := Option.some.inj (sourceP256L12112S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0035.rowP256L12112S7O0 p w inside
  · subst k
    have same : P256L12121S0O0.box = b := Option.some.inj (sourceP256L12121S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0035.rowP256L12121S0O0 p w inside
  · subst k
    have same : P256L12121S2O0.box = b := Option.some.inj (sourceP256L12121S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0035.rowP256L12121S2O0 p w inside
  · subst k
    have same : P256L12121S4O0.box = b := Option.some.inj (sourceP256L12121S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0035.rowP256L12121S4O0 p w inside
  · subst k
    have same : P256L12121S5O0.box = b := Option.some.inj (sourceP256L12121S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0035.rowP256L12121S5O0 p w inside
  · subst k
    have same : P256L12121S6O0.box = b := Option.some.inj (sourceP256L12121S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0035.rowP256L12121S6O0 p w inside
  · subst k
    have same : P256L12121S7O0.box = b := Option.some.inj (sourceP256L12121S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0035.rowP256L12121S7O0 p w inside
  · subst k
    have same : P256L12121S8O0.box = b := Option.some.inj (sourceP256L12121S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0035.rowP256L12121S8O0 p w inside
  · subst k
    have same : P256L12289S0O0.box = b := Option.some.inj (sourceP256L12289S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0035.rowP256L12289S0O0 p w inside
  · subst k
    have same : P256L12289S1O0.box = b := Option.some.inj (sourceP256L12289S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0035.rowP256L12289S1O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0256Block0035
