import Cloud.Route.Crop.AppliedLinksPart0513Block0006
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0513Block0006
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((513,3865,2,0),P513L3865S2O0.box),((513,3869,0,0),P513L3869S0O0.box),((513,3880,2,0),P513L3880S2O0.box),((513,3925,0,0),P513L3925S0O0.box),((513,3962,0,0),P513L3962S0O0.box),((513,3969,0,0),P513L3969S0O0.box),((513,3970,0,0),P513L3970S0O0.box),((513,3971,0,0),P513L3971S0O0.box),((513,3973,0,0),P513L3973S0O0.box),((513,3973,1,0),P513L3973S1O0.box),((513,3974,0,0),P513L3974S0O0.box),((513,3974,5,0),P513L3974S5O0.box),((513,3983,3,0),P513L3983S3O0.box),((513,3991,0,0),P513L3991S0O0.box),((513,3991,1,0),P513L3991S1O0.box),((513,4011,1,0),P513L4011S1O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP513L3865S2O0 : source (513,3865,2,0) = some P513L3865S2O0.box := by decide +kernel
theorem sourceP513L3869S0O0 : source (513,3869,0,0) = some P513L3869S0O0.box := by decide +kernel
theorem sourceP513L3880S2O0 : source (513,3880,2,0) = some P513L3880S2O0.box := by decide +kernel
theorem sourceP513L3925S0O0 : source (513,3925,0,0) = some P513L3925S0O0.box := by decide +kernel
theorem sourceP513L3962S0O0 : source (513,3962,0,0) = some P513L3962S0O0.box := by decide +kernel
theorem sourceP513L3969S0O0 : source (513,3969,0,0) = some P513L3969S0O0.box := by decide +kernel
theorem sourceP513L3970S0O0 : source (513,3970,0,0) = some P513L3970S0O0.box := by decide +kernel
theorem sourceP513L3971S0O0 : source (513,3971,0,0) = some P513L3971S0O0.box := by decide +kernel
theorem sourceP513L3973S0O0 : source (513,3973,0,0) = some P513L3973S0O0.box := by decide +kernel
theorem sourceP513L3973S1O0 : source (513,3973,1,0) = some P513L3973S1O0.box := by decide +kernel
theorem sourceP513L3974S0O0 : source (513,3974,0,0) = some P513L3974S0O0.box := by decide +kernel
theorem sourceP513L3974S5O0 : source (513,3974,5,0) = some P513L3974S5O0.box := by decide +kernel
theorem sourceP513L3983S3O0 : source (513,3983,3,0) = some P513L3983S3O0.box := by decide +kernel
theorem sourceP513L3991S0O0 : source (513,3991,0,0) = some P513L3991S0O0.box := by decide +kernel
theorem sourceP513L3991S1O0 : source (513,3991,1,0) = some P513L3991S1O0.box := by decide +kernel
theorem sourceP513L4011S1O0 : source (513,4011,1,0) = some P513L4011S1O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (513,3865,2,0) ∨ k = (513,3869,0,0) ∨ k = (513,3880,2,0) ∨ k = (513,3925,0,0) ∨ k = (513,3962,0,0) ∨ k = (513,3969,0,0) ∨ k = (513,3970,0,0) ∨ k = (513,3971,0,0) ∨ k = (513,3973,0,0) ∨ k = (513,3973,1,0) ∨ k = (513,3974,0,0) ∨ k = (513,3974,5,0) ∨ k = (513,3983,3,0) ∨ k = (513,3991,0,0) ∨ k = (513,3991,1,0) ∨ k = (513,4011,1,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0513.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P513L3865S2O0.box = b := Option.some.inj (sourceP513L3865S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0006.rowP513L3865S2O0 p w inside
  · subst k
    have same : P513L3869S0O0.box = b := Option.some.inj (sourceP513L3869S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0006.rowP513L3869S0O0 p w inside
  · subst k
    have same : P513L3880S2O0.box = b := Option.some.inj (sourceP513L3880S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0006.rowP513L3880S2O0 p w inside
  · subst k
    have same : P513L3925S0O0.box = b := Option.some.inj (sourceP513L3925S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0006.rowP513L3925S0O0 p w inside
  · subst k
    have same : P513L3962S0O0.box = b := Option.some.inj (sourceP513L3962S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0006.rowP513L3962S0O0 p w inside
  · subst k
    have same : P513L3969S0O0.box = b := Option.some.inj (sourceP513L3969S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0006.rowP513L3969S0O0 p w inside
  · subst k
    have same : P513L3970S0O0.box = b := Option.some.inj (sourceP513L3970S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0006.rowP513L3970S0O0 p w inside
  · subst k
    have same : P513L3971S0O0.box = b := Option.some.inj (sourceP513L3971S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0006.rowP513L3971S0O0 p w inside
  · subst k
    have same : P513L3973S0O0.box = b := Option.some.inj (sourceP513L3973S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0006.rowP513L3973S0O0 p w inside
  · subst k
    have same : P513L3973S1O0.box = b := Option.some.inj (sourceP513L3973S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0006.rowP513L3973S1O0 p w inside
  · subst k
    have same : P513L3974S0O0.box = b := Option.some.inj (sourceP513L3974S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0006.rowP513L3974S0O0 p w inside
  · subst k
    have same : P513L3974S5O0.box = b := Option.some.inj (sourceP513L3974S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0006.rowP513L3974S5O0 p w inside
  · subst k
    have same : P513L3983S3O0.box = b := Option.some.inj (sourceP513L3983S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0006.rowP513L3983S3O0 p w inside
  · subst k
    have same : P513L3991S0O0.box = b := Option.some.inj (sourceP513L3991S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0006.rowP513L3991S0O0 p w inside
  · subst k
    have same : P513L3991S1O0.box = b := Option.some.inj (sourceP513L3991S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0006.rowP513L3991S1O0 p w inside
  · subst k
    have same : P513L4011S1O0.box = b := Option.some.inj (sourceP513L4011S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0006.rowP513L4011S1O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0513Block0006
