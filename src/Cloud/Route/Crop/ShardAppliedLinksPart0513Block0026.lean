import Cloud.Route.Crop.AppliedLinksPart0513Block0026
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0513Block0026
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((513,6889,3,0),P513L6889S3O0.box),((513,6889,4,0),P513L6889S4O0.box),((513,6889,5,0),P513L6889S5O0.box),((513,6889,6,0),P513L6889S6O0.box),((513,6894,0,0),P513L6894S0O0.box),((513,6896,0,0),P513L6896S0O0.box),((513,6900,0,0),P513L6900S0O0.box),((513,6900,3,0),P513L6900S3O0.box),((513,6900,4,0),P513L6900S4O0.box),((513,6903,1,0),P513L6903S1O0.box),((513,6903,2,0),P513L6903S2O0.box),((513,6903,3,0),P513L6903S3O0.box),((513,6903,6,0),P513L6903S6O0.box),((513,6905,4,0),P513L6905S4O0.box),((513,6905,10,0),P513L6905S10O0.box),((513,6905,15,0),P513L6905S15O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP513L6889S3O0 : source (513,6889,3,0) = some P513L6889S3O0.box := by decide +kernel
theorem sourceP513L6889S4O0 : source (513,6889,4,0) = some P513L6889S4O0.box := by decide +kernel
theorem sourceP513L6889S5O0 : source (513,6889,5,0) = some P513L6889S5O0.box := by decide +kernel
theorem sourceP513L6889S6O0 : source (513,6889,6,0) = some P513L6889S6O0.box := by decide +kernel
theorem sourceP513L6894S0O0 : source (513,6894,0,0) = some P513L6894S0O0.box := by decide +kernel
theorem sourceP513L6896S0O0 : source (513,6896,0,0) = some P513L6896S0O0.box := by decide +kernel
theorem sourceP513L6900S0O0 : source (513,6900,0,0) = some P513L6900S0O0.box := by decide +kernel
theorem sourceP513L6900S3O0 : source (513,6900,3,0) = some P513L6900S3O0.box := by decide +kernel
theorem sourceP513L6900S4O0 : source (513,6900,4,0) = some P513L6900S4O0.box := by decide +kernel
theorem sourceP513L6903S1O0 : source (513,6903,1,0) = some P513L6903S1O0.box := by decide +kernel
theorem sourceP513L6903S2O0 : source (513,6903,2,0) = some P513L6903S2O0.box := by decide +kernel
theorem sourceP513L6903S3O0 : source (513,6903,3,0) = some P513L6903S3O0.box := by decide +kernel
theorem sourceP513L6903S6O0 : source (513,6903,6,0) = some P513L6903S6O0.box := by decide +kernel
theorem sourceP513L6905S4O0 : source (513,6905,4,0) = some P513L6905S4O0.box := by decide +kernel
theorem sourceP513L6905S10O0 : source (513,6905,10,0) = some P513L6905S10O0.box := by decide +kernel
theorem sourceP513L6905S15O0 : source (513,6905,15,0) = some P513L6905S15O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (513,6889,3,0) ∨ k = (513,6889,4,0) ∨ k = (513,6889,5,0) ∨ k = (513,6889,6,0) ∨ k = (513,6894,0,0) ∨ k = (513,6896,0,0) ∨ k = (513,6900,0,0) ∨ k = (513,6900,3,0) ∨ k = (513,6900,4,0) ∨ k = (513,6903,1,0) ∨ k = (513,6903,2,0) ∨ k = (513,6903,3,0) ∨ k = (513,6903,6,0) ∨ k = (513,6905,4,0) ∨ k = (513,6905,10,0) ∨ k = (513,6905,15,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0513.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P513L6889S3O0.box = b := Option.some.inj (sourceP513L6889S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0026.rowP513L6889S3O0 p w inside
  · subst k
    have same : P513L6889S4O0.box = b := Option.some.inj (sourceP513L6889S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0026.rowP513L6889S4O0 p w inside
  · subst k
    have same : P513L6889S5O0.box = b := Option.some.inj (sourceP513L6889S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0026.rowP513L6889S5O0 p w inside
  · subst k
    have same : P513L6889S6O0.box = b := Option.some.inj (sourceP513L6889S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0026.rowP513L6889S6O0 p w inside
  · subst k
    have same : P513L6894S0O0.box = b := Option.some.inj (sourceP513L6894S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0026.rowP513L6894S0O0 p w inside
  · subst k
    have same : P513L6896S0O0.box = b := Option.some.inj (sourceP513L6896S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0026.rowP513L6896S0O0 p w inside
  · subst k
    have same : P513L6900S0O0.box = b := Option.some.inj (sourceP513L6900S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0026.rowP513L6900S0O0 p w inside
  · subst k
    have same : P513L6900S3O0.box = b := Option.some.inj (sourceP513L6900S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0026.rowP513L6900S3O0 p w inside
  · subst k
    have same : P513L6900S4O0.box = b := Option.some.inj (sourceP513L6900S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0026.rowP513L6900S4O0 p w inside
  · subst k
    have same : P513L6903S1O0.box = b := Option.some.inj (sourceP513L6903S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0026.rowP513L6903S1O0 p w inside
  · subst k
    have same : P513L6903S2O0.box = b := Option.some.inj (sourceP513L6903S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0026.rowP513L6903S2O0 p w inside
  · subst k
    have same : P513L6903S3O0.box = b := Option.some.inj (sourceP513L6903S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0026.rowP513L6903S3O0 p w inside
  · subst k
    have same : P513L6903S6O0.box = b := Option.some.inj (sourceP513L6903S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0026.rowP513L6903S6O0 p w inside
  · subst k
    have same : P513L6905S4O0.box = b := Option.some.inj (sourceP513L6905S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0026.rowP513L6905S4O0 p w inside
  · subst k
    have same : P513L6905S10O0.box = b := Option.some.inj (sourceP513L6905S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0026.rowP513L6905S10O0 p w inside
  · subst k
    have same : P513L6905S15O0.box = b := Option.some.inj (sourceP513L6905S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0026.rowP513L6905S15O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0513Block0026
