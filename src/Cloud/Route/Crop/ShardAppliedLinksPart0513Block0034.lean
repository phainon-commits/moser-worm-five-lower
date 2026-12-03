import Cloud.Route.Crop.AppliedLinksPart0513Block0034
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0513Block0034
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((513,7622,3,0),P513L7622S3O0.box),((513,7623,8,0),P513L7623S8O0.box),((513,7647,1,0),P513L7647S1O0.box),((513,7672,1,0),P513L7672S1O0.box),((513,7715,3,0),P513L7715S3O0.box),((513,7726,3,0),P513L7726S3O0.box),((513,7726,5,0),P513L7726S5O0.box),((513,7763,2,0),P513L7763S2O0.box),((513,7763,3,0),P513L7763S3O0.box),((513,7773,7,0),P513L7773S7O0.box),((513,7773,8,0),P513L7773S8O0.box),((513,7773,14,0),P513L7773S14O0.box),((513,7773,19,0),P513L7773S19O0.box),((513,7789,2,0),P513L7789S2O0.box),((513,7816,3,0),P513L7816S3O0.box),((513,7816,4,0),P513L7816S4O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP513L7622S3O0 : source (513,7622,3,0) = some P513L7622S3O0.box := by decide +kernel
theorem sourceP513L7623S8O0 : source (513,7623,8,0) = some P513L7623S8O0.box := by decide +kernel
theorem sourceP513L7647S1O0 : source (513,7647,1,0) = some P513L7647S1O0.box := by decide +kernel
theorem sourceP513L7672S1O0 : source (513,7672,1,0) = some P513L7672S1O0.box := by decide +kernel
theorem sourceP513L7715S3O0 : source (513,7715,3,0) = some P513L7715S3O0.box := by decide +kernel
theorem sourceP513L7726S3O0 : source (513,7726,3,0) = some P513L7726S3O0.box := by decide +kernel
theorem sourceP513L7726S5O0 : source (513,7726,5,0) = some P513L7726S5O0.box := by decide +kernel
theorem sourceP513L7763S2O0 : source (513,7763,2,0) = some P513L7763S2O0.box := by decide +kernel
theorem sourceP513L7763S3O0 : source (513,7763,3,0) = some P513L7763S3O0.box := by decide +kernel
theorem sourceP513L7773S7O0 : source (513,7773,7,0) = some P513L7773S7O0.box := by decide +kernel
theorem sourceP513L7773S8O0 : source (513,7773,8,0) = some P513L7773S8O0.box := by decide +kernel
theorem sourceP513L7773S14O0 : source (513,7773,14,0) = some P513L7773S14O0.box := by decide +kernel
theorem sourceP513L7773S19O0 : source (513,7773,19,0) = some P513L7773S19O0.box := by decide +kernel
theorem sourceP513L7789S2O0 : source (513,7789,2,0) = some P513L7789S2O0.box := by decide +kernel
theorem sourceP513L7816S3O0 : source (513,7816,3,0) = some P513L7816S3O0.box := by decide +kernel
theorem sourceP513L7816S4O0 : source (513,7816,4,0) = some P513L7816S4O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (513,7622,3,0) ∨ k = (513,7623,8,0) ∨ k = (513,7647,1,0) ∨ k = (513,7672,1,0) ∨ k = (513,7715,3,0) ∨ k = (513,7726,3,0) ∨ k = (513,7726,5,0) ∨ k = (513,7763,2,0) ∨ k = (513,7763,3,0) ∨ k = (513,7773,7,0) ∨ k = (513,7773,8,0) ∨ k = (513,7773,14,0) ∨ k = (513,7773,19,0) ∨ k = (513,7789,2,0) ∨ k = (513,7816,3,0) ∨ k = (513,7816,4,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0513.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P513L7622S3O0.box = b := Option.some.inj (sourceP513L7622S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0034.rowP513L7622S3O0 p w inside
  · subst k
    have same : P513L7623S8O0.box = b := Option.some.inj (sourceP513L7623S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0034.rowP513L7623S8O0 p w inside
  · subst k
    have same : P513L7647S1O0.box = b := Option.some.inj (sourceP513L7647S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0034.rowP513L7647S1O0 p w inside
  · subst k
    have same : P513L7672S1O0.box = b := Option.some.inj (sourceP513L7672S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0034.rowP513L7672S1O0 p w inside
  · subst k
    have same : P513L7715S3O0.box = b := Option.some.inj (sourceP513L7715S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0034.rowP513L7715S3O0 p w inside
  · subst k
    have same : P513L7726S3O0.box = b := Option.some.inj (sourceP513L7726S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0034.rowP513L7726S3O0 p w inside
  · subst k
    have same : P513L7726S5O0.box = b := Option.some.inj (sourceP513L7726S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0034.rowP513L7726S5O0 p w inside
  · subst k
    have same : P513L7763S2O0.box = b := Option.some.inj (sourceP513L7763S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0034.rowP513L7763S2O0 p w inside
  · subst k
    have same : P513L7763S3O0.box = b := Option.some.inj (sourceP513L7763S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0034.rowP513L7763S3O0 p w inside
  · subst k
    have same : P513L7773S7O0.box = b := Option.some.inj (sourceP513L7773S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0034.rowP513L7773S7O0 p w inside
  · subst k
    have same : P513L7773S8O0.box = b := Option.some.inj (sourceP513L7773S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0034.rowP513L7773S8O0 p w inside
  · subst k
    have same : P513L7773S14O0.box = b := Option.some.inj (sourceP513L7773S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0034.rowP513L7773S14O0 p w inside
  · subst k
    have same : P513L7773S19O0.box = b := Option.some.inj (sourceP513L7773S19O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0034.rowP513L7773S19O0 p w inside
  · subst k
    have same : P513L7789S2O0.box = b := Option.some.inj (sourceP513L7789S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0034.rowP513L7789S2O0 p w inside
  · subst k
    have same : P513L7816S3O0.box = b := Option.some.inj (sourceP513L7816S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0034.rowP513L7816S3O0 p w inside
  · subst k
    have same : P513L7816S4O0.box = b := Option.some.inj (sourceP513L7816S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0034.rowP513L7816S4O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0513Block0034
