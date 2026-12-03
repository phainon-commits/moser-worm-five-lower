import Cloud.Route.Crop.AppliedLinksPart0513Block0041
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0513Block0041
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((513,8811,0,0),P513L8811S0O0.box),((513,8951,0,0),P513L8951S0O0.box),((513,8976,1,0),P513L8976S1O0.box),((513,8991,1,0),P513L8991S1O0.box),((513,9325,1,0),P513L9325S1O0.box),((513,9338,5,0),P513L9338S5O0.box),((513,9338,6,0),P513L9338S6O0.box),((513,9339,3,0),P513L9339S3O0.box),((513,9339,4,0),P513L9339S4O0.box),((513,9429,2,0),P513L9429S2O0.box),((513,9432,0,0),P513L9432S0O0.box),((513,9434,1,0),P513L9434S1O0.box),((513,9496,0,0),P513L9496S0O0.box),((513,9496,1,0),P513L9496S1O0.box),((513,9499,1,0),P513L9499S1O0.box),((513,9499,2,0),P513L9499S2O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP513L8811S0O0 : source (513,8811,0,0) = some P513L8811S0O0.box := by decide +kernel
theorem sourceP513L8951S0O0 : source (513,8951,0,0) = some P513L8951S0O0.box := by decide +kernel
theorem sourceP513L8976S1O0 : source (513,8976,1,0) = some P513L8976S1O0.box := by decide +kernel
theorem sourceP513L8991S1O0 : source (513,8991,1,0) = some P513L8991S1O0.box := by decide +kernel
theorem sourceP513L9325S1O0 : source (513,9325,1,0) = some P513L9325S1O0.box := by decide +kernel
theorem sourceP513L9338S5O0 : source (513,9338,5,0) = some P513L9338S5O0.box := by decide +kernel
theorem sourceP513L9338S6O0 : source (513,9338,6,0) = some P513L9338S6O0.box := by decide +kernel
theorem sourceP513L9339S3O0 : source (513,9339,3,0) = some P513L9339S3O0.box := by decide +kernel
theorem sourceP513L9339S4O0 : source (513,9339,4,0) = some P513L9339S4O0.box := by decide +kernel
theorem sourceP513L9429S2O0 : source (513,9429,2,0) = some P513L9429S2O0.box := by decide +kernel
theorem sourceP513L9432S0O0 : source (513,9432,0,0) = some P513L9432S0O0.box := by decide +kernel
theorem sourceP513L9434S1O0 : source (513,9434,1,0) = some P513L9434S1O0.box := by decide +kernel
theorem sourceP513L9496S0O0 : source (513,9496,0,0) = some P513L9496S0O0.box := by decide +kernel
theorem sourceP513L9496S1O0 : source (513,9496,1,0) = some P513L9496S1O0.box := by decide +kernel
theorem sourceP513L9499S1O0 : source (513,9499,1,0) = some P513L9499S1O0.box := by decide +kernel
theorem sourceP513L9499S2O0 : source (513,9499,2,0) = some P513L9499S2O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (513,8811,0,0) ∨ k = (513,8951,0,0) ∨ k = (513,8976,1,0) ∨ k = (513,8991,1,0) ∨ k = (513,9325,1,0) ∨ k = (513,9338,5,0) ∨ k = (513,9338,6,0) ∨ k = (513,9339,3,0) ∨ k = (513,9339,4,0) ∨ k = (513,9429,2,0) ∨ k = (513,9432,0,0) ∨ k = (513,9434,1,0) ∨ k = (513,9496,0,0) ∨ k = (513,9496,1,0) ∨ k = (513,9499,1,0) ∨ k = (513,9499,2,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0513.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P513L8811S0O0.box = b := Option.some.inj (sourceP513L8811S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0041.rowP513L8811S0O0 p w inside
  · subst k
    have same : P513L8951S0O0.box = b := Option.some.inj (sourceP513L8951S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0041.rowP513L8951S0O0 p w inside
  · subst k
    have same : P513L8976S1O0.box = b := Option.some.inj (sourceP513L8976S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0041.rowP513L8976S1O0 p w inside
  · subst k
    have same : P513L8991S1O0.box = b := Option.some.inj (sourceP513L8991S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0041.rowP513L8991S1O0 p w inside
  · subst k
    have same : P513L9325S1O0.box = b := Option.some.inj (sourceP513L9325S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0041.rowP513L9325S1O0 p w inside
  · subst k
    have same : P513L9338S5O0.box = b := Option.some.inj (sourceP513L9338S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0041.rowP513L9338S5O0 p w inside
  · subst k
    have same : P513L9338S6O0.box = b := Option.some.inj (sourceP513L9338S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0041.rowP513L9338S6O0 p w inside
  · subst k
    have same : P513L9339S3O0.box = b := Option.some.inj (sourceP513L9339S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0041.rowP513L9339S3O0 p w inside
  · subst k
    have same : P513L9339S4O0.box = b := Option.some.inj (sourceP513L9339S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0041.rowP513L9339S4O0 p w inside
  · subst k
    have same : P513L9429S2O0.box = b := Option.some.inj (sourceP513L9429S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0041.rowP513L9429S2O0 p w inside
  · subst k
    have same : P513L9432S0O0.box = b := Option.some.inj (sourceP513L9432S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0041.rowP513L9432S0O0 p w inside
  · subst k
    have same : P513L9434S1O0.box = b := Option.some.inj (sourceP513L9434S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0041.rowP513L9434S1O0 p w inside
  · subst k
    have same : P513L9496S0O0.box = b := Option.some.inj (sourceP513L9496S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0041.rowP513L9496S0O0 p w inside
  · subst k
    have same : P513L9496S1O0.box = b := Option.some.inj (sourceP513L9496S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0041.rowP513L9496S1O0 p w inside
  · subst k
    have same : P513L9499S1O0.box = b := Option.some.inj (sourceP513L9499S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0041.rowP513L9499S1O0 p w inside
  · subst k
    have same : P513L9499S2O0.box = b := Option.some.inj (sourceP513L9499S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0041.rowP513L9499S2O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0513Block0041
