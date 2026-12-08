import Cloud.Route.Crop.AppliedLinksPart0513Block0008
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0513Block0008
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((513,4070,2,0),P513L4070S2O0.box),((513,4070,4,0),P513L4070S4O0.box),((513,4076,0,0),P513L4076S0O0.box),((513,4083,0,0),P513L4083S0O0.box),((513,4089,0,0),P513L4089S0O0.box),((513,4096,1,0),P513L4096S1O0.box),((513,4107,2,0),P513L4107S2O0.box),((513,4107,6,0),P513L4107S6O0.box),((513,4146,2,0),P513L4146S2O0.box),((513,4161,1,0),P513L4161S1O0.box),((513,4164,0,0),P513L4164S0O0.box),((513,4171,3,0),P513L4171S3O0.box),((513,4173,2,0),P513L4173S2O0.box),((513,4179,2,0),P513L4179S2O0.box),((513,4183,2,0),P513L4183S2O0.box),((513,4183,3,0),P513L4183S3O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP513L4070S2O0 : source (513,4070,2,0) = some P513L4070S2O0.box := by decide +kernel
theorem sourceP513L4070S4O0 : source (513,4070,4,0) = some P513L4070S4O0.box := by decide +kernel
theorem sourceP513L4076S0O0 : source (513,4076,0,0) = some P513L4076S0O0.box := by decide +kernel
theorem sourceP513L4083S0O0 : source (513,4083,0,0) = some P513L4083S0O0.box := by decide +kernel
theorem sourceP513L4089S0O0 : source (513,4089,0,0) = some P513L4089S0O0.box := by decide +kernel
theorem sourceP513L4096S1O0 : source (513,4096,1,0) = some P513L4096S1O0.box := by decide +kernel
theorem sourceP513L4107S2O0 : source (513,4107,2,0) = some P513L4107S2O0.box := by decide +kernel
theorem sourceP513L4107S6O0 : source (513,4107,6,0) = some P513L4107S6O0.box := by decide +kernel
theorem sourceP513L4146S2O0 : source (513,4146,2,0) = some P513L4146S2O0.box := by decide +kernel
theorem sourceP513L4161S1O0 : source (513,4161,1,0) = some P513L4161S1O0.box := by decide +kernel
theorem sourceP513L4164S0O0 : source (513,4164,0,0) = some P513L4164S0O0.box := by decide +kernel
theorem sourceP513L4171S3O0 : source (513,4171,3,0) = some P513L4171S3O0.box := by decide +kernel
theorem sourceP513L4173S2O0 : source (513,4173,2,0) = some P513L4173S2O0.box := by decide +kernel
theorem sourceP513L4179S2O0 : source (513,4179,2,0) = some P513L4179S2O0.box := by decide +kernel
theorem sourceP513L4183S2O0 : source (513,4183,2,0) = some P513L4183S2O0.box := by decide +kernel
theorem sourceP513L4183S3O0 : source (513,4183,3,0) = some P513L4183S3O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (513,4070,2,0) ∨ k = (513,4070,4,0) ∨ k = (513,4076,0,0) ∨ k = (513,4083,0,0) ∨ k = (513,4089,0,0) ∨ k = (513,4096,1,0) ∨ k = (513,4107,2,0) ∨ k = (513,4107,6,0) ∨ k = (513,4146,2,0) ∨ k = (513,4161,1,0) ∨ k = (513,4164,0,0) ∨ k = (513,4171,3,0) ∨ k = (513,4173,2,0) ∨ k = (513,4179,2,0) ∨ k = (513,4183,2,0) ∨ k = (513,4183,3,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0513.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P513L4070S2O0.box = b := Option.some.inj (sourceP513L4070S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0008.rowP513L4070S2O0 p w inside
  · subst k
    have same : P513L4070S4O0.box = b := Option.some.inj (sourceP513L4070S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0008.rowP513L4070S4O0 p w inside
  · subst k
    have same : P513L4076S0O0.box = b := Option.some.inj (sourceP513L4076S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0008.rowP513L4076S0O0 p w inside
  · subst k
    have same : P513L4083S0O0.box = b := Option.some.inj (sourceP513L4083S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0008.rowP513L4083S0O0 p w inside
  · subst k
    have same : P513L4089S0O0.box = b := Option.some.inj (sourceP513L4089S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0008.rowP513L4089S0O0 p w inside
  · subst k
    have same : P513L4096S1O0.box = b := Option.some.inj (sourceP513L4096S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0008.rowP513L4096S1O0 p w inside
  · subst k
    have same : P513L4107S2O0.box = b := Option.some.inj (sourceP513L4107S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0008.rowP513L4107S2O0 p w inside
  · subst k
    have same : P513L4107S6O0.box = b := Option.some.inj (sourceP513L4107S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0008.rowP513L4107S6O0 p w inside
  · subst k
    have same : P513L4146S2O0.box = b := Option.some.inj (sourceP513L4146S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0008.rowP513L4146S2O0 p w inside
  · subst k
    have same : P513L4161S1O0.box = b := Option.some.inj (sourceP513L4161S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0008.rowP513L4161S1O0 p w inside
  · subst k
    have same : P513L4164S0O0.box = b := Option.some.inj (sourceP513L4164S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0008.rowP513L4164S0O0 p w inside
  · subst k
    have same : P513L4171S3O0.box = b := Option.some.inj (sourceP513L4171S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0008.rowP513L4171S3O0 p w inside
  · subst k
    have same : P513L4173S2O0.box = b := Option.some.inj (sourceP513L4173S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0008.rowP513L4173S2O0 p w inside
  · subst k
    have same : P513L4179S2O0.box = b := Option.some.inj (sourceP513L4179S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0008.rowP513L4179S2O0 p w inside
  · subst k
    have same : P513L4183S2O0.box = b := Option.some.inj (sourceP513L4183S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0008.rowP513L4183S2O0 p w inside
  · subst k
    have same : P513L4183S3O0.box = b := Option.some.inj (sourceP513L4183S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0008.rowP513L4183S3O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0513Block0008
