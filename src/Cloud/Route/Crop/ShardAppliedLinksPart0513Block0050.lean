import Cloud.Route.Crop.AppliedLinksPart0513Block0050
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0513Block0050
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((513,10199,15,0),P513L10199S15O0.box),((513,10267,3,0),P513L10267S3O0.box),((513,10376,1,0),P513L10376S1O0.box),((513,10478,2,0),P513L10478S2O0.box),((513,10478,3,0),P513L10478S3O0.box),((513,10478,4,0),P513L10478S4O0.box),((513,10481,0,0),P513L10481S0O0.box),((513,10481,1,0),P513L10481S1O0.box),((513,10481,2,0),P513L10481S2O0.box),((513,10481,3,0),P513L10481S3O0.box),((513,11093,0,0),P513L11093S0O0.box),((513,11230,1,0),P513L11230S1O0.box),((513,11230,2,0),P513L11230S2O0.box),((513,11230,3,0),P513L11230S3O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP513L10199S15O0 : source (513,10199,15,0) = some P513L10199S15O0.box := by decide +kernel
theorem sourceP513L10267S3O0 : source (513,10267,3,0) = some P513L10267S3O0.box := by decide +kernel
theorem sourceP513L10376S1O0 : source (513,10376,1,0) = some P513L10376S1O0.box := by decide +kernel
theorem sourceP513L10478S2O0 : source (513,10478,2,0) = some P513L10478S2O0.box := by decide +kernel
theorem sourceP513L10478S3O0 : source (513,10478,3,0) = some P513L10478S3O0.box := by decide +kernel
theorem sourceP513L10478S4O0 : source (513,10478,4,0) = some P513L10478S4O0.box := by decide +kernel
theorem sourceP513L10481S0O0 : source (513,10481,0,0) = some P513L10481S0O0.box := by decide +kernel
theorem sourceP513L10481S1O0 : source (513,10481,1,0) = some P513L10481S1O0.box := by decide +kernel
theorem sourceP513L10481S2O0 : source (513,10481,2,0) = some P513L10481S2O0.box := by decide +kernel
theorem sourceP513L10481S3O0 : source (513,10481,3,0) = some P513L10481S3O0.box := by decide +kernel
theorem sourceP513L11093S0O0 : source (513,11093,0,0) = some P513L11093S0O0.box := by decide +kernel
theorem sourceP513L11230S1O0 : source (513,11230,1,0) = some P513L11230S1O0.box := by decide +kernel
theorem sourceP513L11230S2O0 : source (513,11230,2,0) = some P513L11230S2O0.box := by decide +kernel
theorem sourceP513L11230S3O0 : source (513,11230,3,0) = some P513L11230S3O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (513,10199,15,0) ∨ k = (513,10267,3,0) ∨ k = (513,10376,1,0) ∨ k = (513,10478,2,0) ∨ k = (513,10478,3,0) ∨ k = (513,10478,4,0) ∨ k = (513,10481,0,0) ∨ k = (513,10481,1,0) ∨ k = (513,10481,2,0) ∨ k = (513,10481,3,0) ∨ k = (513,11093,0,0) ∨ k = (513,11230,1,0) ∨ k = (513,11230,2,0) ∨ k = (513,11230,3,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0513.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13
  · subst k
    have same : P513L10199S15O0.box = b := Option.some.inj (sourceP513L10199S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0050.rowP513L10199S15O0 p w inside
  · subst k
    have same : P513L10267S3O0.box = b := Option.some.inj (sourceP513L10267S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0050.rowP513L10267S3O0 p w inside
  · subst k
    have same : P513L10376S1O0.box = b := Option.some.inj (sourceP513L10376S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0050.rowP513L10376S1O0 p w inside
  · subst k
    have same : P513L10478S2O0.box = b := Option.some.inj (sourceP513L10478S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0050.rowP513L10478S2O0 p w inside
  · subst k
    have same : P513L10478S3O0.box = b := Option.some.inj (sourceP513L10478S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0050.rowP513L10478S3O0 p w inside
  · subst k
    have same : P513L10478S4O0.box = b := Option.some.inj (sourceP513L10478S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0050.rowP513L10478S4O0 p w inside
  · subst k
    have same : P513L10481S0O0.box = b := Option.some.inj (sourceP513L10481S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0050.rowP513L10481S0O0 p w inside
  · subst k
    have same : P513L10481S1O0.box = b := Option.some.inj (sourceP513L10481S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0050.rowP513L10481S1O0 p w inside
  · subst k
    have same : P513L10481S2O0.box = b := Option.some.inj (sourceP513L10481S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0050.rowP513L10481S2O0 p w inside
  · subst k
    have same : P513L10481S3O0.box = b := Option.some.inj (sourceP513L10481S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0050.rowP513L10481S3O0 p w inside
  · subst k
    have same : P513L11093S0O0.box = b := Option.some.inj (sourceP513L11093S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0050.rowP513L11093S0O0 p w inside
  · subst k
    have same : P513L11230S1O0.box = b := Option.some.inj (sourceP513L11230S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0050.rowP513L11230S1O0 p w inside
  · subst k
    have same : P513L11230S2O0.box = b := Option.some.inj (sourceP513L11230S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0050.rowP513L11230S2O0 p w inside
  · subst k
    have same : P513L11230S3O0.box = b := Option.some.inj (sourceP513L11230S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0050.rowP513L11230S3O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0513Block0050
