import Cloud.Route.Crop.AppliedLinksPart0513Block0000
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0513Block0000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((513,635,0,0),P513L635S0O0.box),((513,760,0,0),P513L760S0O0.box),((513,760,2,0),P513L760S2O0.box),((513,781,0,0),P513L781S0O0.box),((513,781,3,0),P513L781S3O0.box),((513,789,1,0),P513L789S1O0.box),((513,789,2,0),P513L789S2O0.box),((513,806,0,0),P513L806S0O0.box),((513,806,1,0),P513L806S1O0.box),((513,809,0,0),P513L809S0O0.box),((513,809,1,0),P513L809S1O0.box),((513,814,2,0),P513L814S2O0.box),((513,814,3,0),P513L814S3O0.box),((513,923,2,0),P513L923S2O0.box),((513,972,0,0),P513L972S0O0.box),((513,972,2,0),P513L972S2O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP513L635S0O0 : source (513,635,0,0) = some P513L635S0O0.box := by decide +kernel
theorem sourceP513L760S0O0 : source (513,760,0,0) = some P513L760S0O0.box := by decide +kernel
theorem sourceP513L760S2O0 : source (513,760,2,0) = some P513L760S2O0.box := by decide +kernel
theorem sourceP513L781S0O0 : source (513,781,0,0) = some P513L781S0O0.box := by decide +kernel
theorem sourceP513L781S3O0 : source (513,781,3,0) = some P513L781S3O0.box := by decide +kernel
theorem sourceP513L789S1O0 : source (513,789,1,0) = some P513L789S1O0.box := by decide +kernel
theorem sourceP513L789S2O0 : source (513,789,2,0) = some P513L789S2O0.box := by decide +kernel
theorem sourceP513L806S0O0 : source (513,806,0,0) = some P513L806S0O0.box := by decide +kernel
theorem sourceP513L806S1O0 : source (513,806,1,0) = some P513L806S1O0.box := by decide +kernel
theorem sourceP513L809S0O0 : source (513,809,0,0) = some P513L809S0O0.box := by decide +kernel
theorem sourceP513L809S1O0 : source (513,809,1,0) = some P513L809S1O0.box := by decide +kernel
theorem sourceP513L814S2O0 : source (513,814,2,0) = some P513L814S2O0.box := by decide +kernel
theorem sourceP513L814S3O0 : source (513,814,3,0) = some P513L814S3O0.box := by decide +kernel
theorem sourceP513L923S2O0 : source (513,923,2,0) = some P513L923S2O0.box := by decide +kernel
theorem sourceP513L972S0O0 : source (513,972,0,0) = some P513L972S0O0.box := by decide +kernel
theorem sourceP513L972S2O0 : source (513,972,2,0) = some P513L972S2O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (513,635,0,0) ∨ k = (513,760,0,0) ∨ k = (513,760,2,0) ∨ k = (513,781,0,0) ∨ k = (513,781,3,0) ∨ k = (513,789,1,0) ∨ k = (513,789,2,0) ∨ k = (513,806,0,0) ∨ k = (513,806,1,0) ∨ k = (513,809,0,0) ∨ k = (513,809,1,0) ∨ k = (513,814,2,0) ∨ k = (513,814,3,0) ∨ k = (513,923,2,0) ∨ k = (513,972,0,0) ∨ k = (513,972,2,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0513.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P513L635S0O0.box = b := Option.some.inj (sourceP513L635S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0000.rowP513L635S0O0 p w inside
  · subst k
    have same : P513L760S0O0.box = b := Option.some.inj (sourceP513L760S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0000.rowP513L760S0O0 p w inside
  · subst k
    have same : P513L760S2O0.box = b := Option.some.inj (sourceP513L760S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0000.rowP513L760S2O0 p w inside
  · subst k
    have same : P513L781S0O0.box = b := Option.some.inj (sourceP513L781S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0000.rowP513L781S0O0 p w inside
  · subst k
    have same : P513L781S3O0.box = b := Option.some.inj (sourceP513L781S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0000.rowP513L781S3O0 p w inside
  · subst k
    have same : P513L789S1O0.box = b := Option.some.inj (sourceP513L789S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0000.rowP513L789S1O0 p w inside
  · subst k
    have same : P513L789S2O0.box = b := Option.some.inj (sourceP513L789S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0000.rowP513L789S2O0 p w inside
  · subst k
    have same : P513L806S0O0.box = b := Option.some.inj (sourceP513L806S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0000.rowP513L806S0O0 p w inside
  · subst k
    have same : P513L806S1O0.box = b := Option.some.inj (sourceP513L806S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0000.rowP513L806S1O0 p w inside
  · subst k
    have same : P513L809S0O0.box = b := Option.some.inj (sourceP513L809S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0000.rowP513L809S0O0 p w inside
  · subst k
    have same : P513L809S1O0.box = b := Option.some.inj (sourceP513L809S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0000.rowP513L809S1O0 p w inside
  · subst k
    have same : P513L814S2O0.box = b := Option.some.inj (sourceP513L814S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0000.rowP513L814S2O0 p w inside
  · subst k
    have same : P513L814S3O0.box = b := Option.some.inj (sourceP513L814S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0000.rowP513L814S3O0 p w inside
  · subst k
    have same : P513L923S2O0.box = b := Option.some.inj (sourceP513L923S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0000.rowP513L923S2O0 p w inside
  · subst k
    have same : P513L972S0O0.box = b := Option.some.inj (sourceP513L972S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0000.rowP513L972S0O0 p w inside
  · subst k
    have same : P513L972S2O0.box = b := Option.some.inj (sourceP513L972S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0000.rowP513L972S2O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0513Block0000
