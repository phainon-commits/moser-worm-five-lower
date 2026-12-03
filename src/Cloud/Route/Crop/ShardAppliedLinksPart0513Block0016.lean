import Cloud.Route.Crop.AppliedLinksPart0513Block0016
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0513Block0016
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((513,5310,1,0),P513L5310S1O0.box),((513,5310,2,0),P513L5310S2O0.box),((513,5310,5,0),P513L5310S5O0.box),((513,5310,6,0),P513L5310S6O0.box),((513,5312,0,0),P513L5312S0O0.box),((513,5312,1,0),P513L5312S1O0.box),((513,5312,3,0),P513L5312S3O0.box),((513,5312,7,0),P513L5312S7O0.box),((513,5315,0,0),P513L5315S0O0.box),((513,5315,1,0),P513L5315S1O0.box),((513,5315,3,0),P513L5315S3O0.box),((513,5316,0,0),P513L5316S0O0.box),((513,5472,0,0),P513L5472S0O0.box),((513,5472,1,0),P513L5472S1O0.box),((513,5472,3,0),P513L5472S3O0.box),((513,5472,4,0),P513L5472S4O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP513L5310S1O0 : source (513,5310,1,0) = some P513L5310S1O0.box := by decide +kernel
theorem sourceP513L5310S2O0 : source (513,5310,2,0) = some P513L5310S2O0.box := by decide +kernel
theorem sourceP513L5310S5O0 : source (513,5310,5,0) = some P513L5310S5O0.box := by decide +kernel
theorem sourceP513L5310S6O0 : source (513,5310,6,0) = some P513L5310S6O0.box := by decide +kernel
theorem sourceP513L5312S0O0 : source (513,5312,0,0) = some P513L5312S0O0.box := by decide +kernel
theorem sourceP513L5312S1O0 : source (513,5312,1,0) = some P513L5312S1O0.box := by decide +kernel
theorem sourceP513L5312S3O0 : source (513,5312,3,0) = some P513L5312S3O0.box := by decide +kernel
theorem sourceP513L5312S7O0 : source (513,5312,7,0) = some P513L5312S7O0.box := by decide +kernel
theorem sourceP513L5315S0O0 : source (513,5315,0,0) = some P513L5315S0O0.box := by decide +kernel
theorem sourceP513L5315S1O0 : source (513,5315,1,0) = some P513L5315S1O0.box := by decide +kernel
theorem sourceP513L5315S3O0 : source (513,5315,3,0) = some P513L5315S3O0.box := by decide +kernel
theorem sourceP513L5316S0O0 : source (513,5316,0,0) = some P513L5316S0O0.box := by decide +kernel
theorem sourceP513L5472S0O0 : source (513,5472,0,0) = some P513L5472S0O0.box := by decide +kernel
theorem sourceP513L5472S1O0 : source (513,5472,1,0) = some P513L5472S1O0.box := by decide +kernel
theorem sourceP513L5472S3O0 : source (513,5472,3,0) = some P513L5472S3O0.box := by decide +kernel
theorem sourceP513L5472S4O0 : source (513,5472,4,0) = some P513L5472S4O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (513,5310,1,0) ∨ k = (513,5310,2,0) ∨ k = (513,5310,5,0) ∨ k = (513,5310,6,0) ∨ k = (513,5312,0,0) ∨ k = (513,5312,1,0) ∨ k = (513,5312,3,0) ∨ k = (513,5312,7,0) ∨ k = (513,5315,0,0) ∨ k = (513,5315,1,0) ∨ k = (513,5315,3,0) ∨ k = (513,5316,0,0) ∨ k = (513,5472,0,0) ∨ k = (513,5472,1,0) ∨ k = (513,5472,3,0) ∨ k = (513,5472,4,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0513.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P513L5310S1O0.box = b := Option.some.inj (sourceP513L5310S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0016.rowP513L5310S1O0 p w inside
  · subst k
    have same : P513L5310S2O0.box = b := Option.some.inj (sourceP513L5310S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0016.rowP513L5310S2O0 p w inside
  · subst k
    have same : P513L5310S5O0.box = b := Option.some.inj (sourceP513L5310S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0016.rowP513L5310S5O0 p w inside
  · subst k
    have same : P513L5310S6O0.box = b := Option.some.inj (sourceP513L5310S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0016.rowP513L5310S6O0 p w inside
  · subst k
    have same : P513L5312S0O0.box = b := Option.some.inj (sourceP513L5312S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0016.rowP513L5312S0O0 p w inside
  · subst k
    have same : P513L5312S1O0.box = b := Option.some.inj (sourceP513L5312S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0016.rowP513L5312S1O0 p w inside
  · subst k
    have same : P513L5312S3O0.box = b := Option.some.inj (sourceP513L5312S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0016.rowP513L5312S3O0 p w inside
  · subst k
    have same : P513L5312S7O0.box = b := Option.some.inj (sourceP513L5312S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0016.rowP513L5312S7O0 p w inside
  · subst k
    have same : P513L5315S0O0.box = b := Option.some.inj (sourceP513L5315S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0016.rowP513L5315S0O0 p w inside
  · subst k
    have same : P513L5315S1O0.box = b := Option.some.inj (sourceP513L5315S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0016.rowP513L5315S1O0 p w inside
  · subst k
    have same : P513L5315S3O0.box = b := Option.some.inj (sourceP513L5315S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0016.rowP513L5315S3O0 p w inside
  · subst k
    have same : P513L5316S0O0.box = b := Option.some.inj (sourceP513L5316S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0016.rowP513L5316S0O0 p w inside
  · subst k
    have same : P513L5472S0O0.box = b := Option.some.inj (sourceP513L5472S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0016.rowP513L5472S0O0 p w inside
  · subst k
    have same : P513L5472S1O0.box = b := Option.some.inj (sourceP513L5472S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0016.rowP513L5472S1O0 p w inside
  · subst k
    have same : P513L5472S3O0.box = b := Option.some.inj (sourceP513L5472S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0016.rowP513L5472S3O0 p w inside
  · subst k
    have same : P513L5472S4O0.box = b := Option.some.inj (sourceP513L5472S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0016.rowP513L5472S4O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0513Block0016
