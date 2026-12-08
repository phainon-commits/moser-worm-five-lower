import Cloud.Route.Crop.AppliedLinksPart0513Block0005
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0513Block0005
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((513,3373,3,0),P513L3373S3O0.box),((513,3373,4,0),P513L3373S4O0.box),((513,3450,3,0),P513L3450S3O0.box),((513,3458,1,0),P513L3458S1O0.box),((513,3459,2,0),P513L3459S2O0.box),((513,3473,0,0),P513L3473S0O0.box),((513,3473,1,0),P513L3473S1O0.box),((513,3560,0,0),P513L3560S0O0.box),((513,3572,1,0),P513L3572S1O0.box),((513,3599,1,0),P513L3599S1O0.box),((513,3715,0,0),P513L3715S0O0.box),((513,3864,0,0),P513L3864S0O0.box),((513,3864,1,0),P513L3864S1O0.box),((513,3864,2,0),P513L3864S2O0.box),((513,3864,3,0),P513L3864S3O0.box),((513,3865,0,0),P513L3865S0O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP513L3373S3O0 : source (513,3373,3,0) = some P513L3373S3O0.box := by decide +kernel
theorem sourceP513L3373S4O0 : source (513,3373,4,0) = some P513L3373S4O0.box := by decide +kernel
theorem sourceP513L3450S3O0 : source (513,3450,3,0) = some P513L3450S3O0.box := by decide +kernel
theorem sourceP513L3458S1O0 : source (513,3458,1,0) = some P513L3458S1O0.box := by decide +kernel
theorem sourceP513L3459S2O0 : source (513,3459,2,0) = some P513L3459S2O0.box := by decide +kernel
theorem sourceP513L3473S0O0 : source (513,3473,0,0) = some P513L3473S0O0.box := by decide +kernel
theorem sourceP513L3473S1O0 : source (513,3473,1,0) = some P513L3473S1O0.box := by decide +kernel
theorem sourceP513L3560S0O0 : source (513,3560,0,0) = some P513L3560S0O0.box := by decide +kernel
theorem sourceP513L3572S1O0 : source (513,3572,1,0) = some P513L3572S1O0.box := by decide +kernel
theorem sourceP513L3599S1O0 : source (513,3599,1,0) = some P513L3599S1O0.box := by decide +kernel
theorem sourceP513L3715S0O0 : source (513,3715,0,0) = some P513L3715S0O0.box := by decide +kernel
theorem sourceP513L3864S0O0 : source (513,3864,0,0) = some P513L3864S0O0.box := by decide +kernel
theorem sourceP513L3864S1O0 : source (513,3864,1,0) = some P513L3864S1O0.box := by decide +kernel
theorem sourceP513L3864S2O0 : source (513,3864,2,0) = some P513L3864S2O0.box := by decide +kernel
theorem sourceP513L3864S3O0 : source (513,3864,3,0) = some P513L3864S3O0.box := by decide +kernel
theorem sourceP513L3865S0O0 : source (513,3865,0,0) = some P513L3865S0O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (513,3373,3,0) ∨ k = (513,3373,4,0) ∨ k = (513,3450,3,0) ∨ k = (513,3458,1,0) ∨ k = (513,3459,2,0) ∨ k = (513,3473,0,0) ∨ k = (513,3473,1,0) ∨ k = (513,3560,0,0) ∨ k = (513,3572,1,0) ∨ k = (513,3599,1,0) ∨ k = (513,3715,0,0) ∨ k = (513,3864,0,0) ∨ k = (513,3864,1,0) ∨ k = (513,3864,2,0) ∨ k = (513,3864,3,0) ∨ k = (513,3865,0,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0513.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P513L3373S3O0.box = b := Option.some.inj (sourceP513L3373S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0005.rowP513L3373S3O0 p w inside
  · subst k
    have same : P513L3373S4O0.box = b := Option.some.inj (sourceP513L3373S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0005.rowP513L3373S4O0 p w inside
  · subst k
    have same : P513L3450S3O0.box = b := Option.some.inj (sourceP513L3450S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0005.rowP513L3450S3O0 p w inside
  · subst k
    have same : P513L3458S1O0.box = b := Option.some.inj (sourceP513L3458S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0005.rowP513L3458S1O0 p w inside
  · subst k
    have same : P513L3459S2O0.box = b := Option.some.inj (sourceP513L3459S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0005.rowP513L3459S2O0 p w inside
  · subst k
    have same : P513L3473S0O0.box = b := Option.some.inj (sourceP513L3473S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0005.rowP513L3473S0O0 p w inside
  · subst k
    have same : P513L3473S1O0.box = b := Option.some.inj (sourceP513L3473S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0005.rowP513L3473S1O0 p w inside
  · subst k
    have same : P513L3560S0O0.box = b := Option.some.inj (sourceP513L3560S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0005.rowP513L3560S0O0 p w inside
  · subst k
    have same : P513L3572S1O0.box = b := Option.some.inj (sourceP513L3572S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0005.rowP513L3572S1O0 p w inside
  · subst k
    have same : P513L3599S1O0.box = b := Option.some.inj (sourceP513L3599S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0005.rowP513L3599S1O0 p w inside
  · subst k
    have same : P513L3715S0O0.box = b := Option.some.inj (sourceP513L3715S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0005.rowP513L3715S0O0 p w inside
  · subst k
    have same : P513L3864S0O0.box = b := Option.some.inj (sourceP513L3864S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0005.rowP513L3864S0O0 p w inside
  · subst k
    have same : P513L3864S1O0.box = b := Option.some.inj (sourceP513L3864S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0005.rowP513L3864S1O0 p w inside
  · subst k
    have same : P513L3864S2O0.box = b := Option.some.inj (sourceP513L3864S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0005.rowP513L3864S2O0 p w inside
  · subst k
    have same : P513L3864S3O0.box = b := Option.some.inj (sourceP513L3864S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0005.rowP513L3864S3O0 p w inside
  · subst k
    have same : P513L3865S0O0.box = b := Option.some.inj (sourceP513L3865S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0005.rowP513L3865S0O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0513Block0005
