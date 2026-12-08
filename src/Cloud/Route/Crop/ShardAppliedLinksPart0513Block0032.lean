import Cloud.Route.Crop.AppliedLinksPart0513Block0032
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0513Block0032
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((513,7524,3,0),P513L7524S3O0.box),((513,7525,0,0),P513L7525S0O0.box),((513,7525,6,0),P513L7525S6O0.box),((513,7542,12,0),P513L7542S12O0.box),((513,7546,2,0),P513L7546S2O0.box),((513,7546,3,0),P513L7546S3O0.box),((513,7560,1,0),P513L7560S1O0.box),((513,7567,1,0),P513L7567S1O0.box),((513,7567,2,0),P513L7567S2O0.box),((513,7570,1,0),P513L7570S1O0.box),((513,7579,3,0),P513L7579S3O0.box),((513,7580,1,0),P513L7580S1O0.box),((513,7580,2,0),P513L7580S2O0.box),((513,7580,4,0),P513L7580S4O0.box),((513,7592,1,0),P513L7592S1O0.box),((513,7592,2,0),P513L7592S2O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP513L7524S3O0 : source (513,7524,3,0) = some P513L7524S3O0.box := by decide +kernel
theorem sourceP513L7525S0O0 : source (513,7525,0,0) = some P513L7525S0O0.box := by decide +kernel
theorem sourceP513L7525S6O0 : source (513,7525,6,0) = some P513L7525S6O0.box := by decide +kernel
theorem sourceP513L7542S12O0 : source (513,7542,12,0) = some P513L7542S12O0.box := by decide +kernel
theorem sourceP513L7546S2O0 : source (513,7546,2,0) = some P513L7546S2O0.box := by decide +kernel
theorem sourceP513L7546S3O0 : source (513,7546,3,0) = some P513L7546S3O0.box := by decide +kernel
theorem sourceP513L7560S1O0 : source (513,7560,1,0) = some P513L7560S1O0.box := by decide +kernel
theorem sourceP513L7567S1O0 : source (513,7567,1,0) = some P513L7567S1O0.box := by decide +kernel
theorem sourceP513L7567S2O0 : source (513,7567,2,0) = some P513L7567S2O0.box := by decide +kernel
theorem sourceP513L7570S1O0 : source (513,7570,1,0) = some P513L7570S1O0.box := by decide +kernel
theorem sourceP513L7579S3O0 : source (513,7579,3,0) = some P513L7579S3O0.box := by decide +kernel
theorem sourceP513L7580S1O0 : source (513,7580,1,0) = some P513L7580S1O0.box := by decide +kernel
theorem sourceP513L7580S2O0 : source (513,7580,2,0) = some P513L7580S2O0.box := by decide +kernel
theorem sourceP513L7580S4O0 : source (513,7580,4,0) = some P513L7580S4O0.box := by decide +kernel
theorem sourceP513L7592S1O0 : source (513,7592,1,0) = some P513L7592S1O0.box := by decide +kernel
theorem sourceP513L7592S2O0 : source (513,7592,2,0) = some P513L7592S2O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (513,7524,3,0) ∨ k = (513,7525,0,0) ∨ k = (513,7525,6,0) ∨ k = (513,7542,12,0) ∨ k = (513,7546,2,0) ∨ k = (513,7546,3,0) ∨ k = (513,7560,1,0) ∨ k = (513,7567,1,0) ∨ k = (513,7567,2,0) ∨ k = (513,7570,1,0) ∨ k = (513,7579,3,0) ∨ k = (513,7580,1,0) ∨ k = (513,7580,2,0) ∨ k = (513,7580,4,0) ∨ k = (513,7592,1,0) ∨ k = (513,7592,2,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0513.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P513L7524S3O0.box = b := Option.some.inj (sourceP513L7524S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0032.rowP513L7524S3O0 p w inside
  · subst k
    have same : P513L7525S0O0.box = b := Option.some.inj (sourceP513L7525S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0032.rowP513L7525S0O0 p w inside
  · subst k
    have same : P513L7525S6O0.box = b := Option.some.inj (sourceP513L7525S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0032.rowP513L7525S6O0 p w inside
  · subst k
    have same : P513L7542S12O0.box = b := Option.some.inj (sourceP513L7542S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0032.rowP513L7542S12O0 p w inside
  · subst k
    have same : P513L7546S2O0.box = b := Option.some.inj (sourceP513L7546S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0032.rowP513L7546S2O0 p w inside
  · subst k
    have same : P513L7546S3O0.box = b := Option.some.inj (sourceP513L7546S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0032.rowP513L7546S3O0 p w inside
  · subst k
    have same : P513L7560S1O0.box = b := Option.some.inj (sourceP513L7560S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0032.rowP513L7560S1O0 p w inside
  · subst k
    have same : P513L7567S1O0.box = b := Option.some.inj (sourceP513L7567S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0032.rowP513L7567S1O0 p w inside
  · subst k
    have same : P513L7567S2O0.box = b := Option.some.inj (sourceP513L7567S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0032.rowP513L7567S2O0 p w inside
  · subst k
    have same : P513L7570S1O0.box = b := Option.some.inj (sourceP513L7570S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0032.rowP513L7570S1O0 p w inside
  · subst k
    have same : P513L7579S3O0.box = b := Option.some.inj (sourceP513L7579S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0032.rowP513L7579S3O0 p w inside
  · subst k
    have same : P513L7580S1O0.box = b := Option.some.inj (sourceP513L7580S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0032.rowP513L7580S1O0 p w inside
  · subst k
    have same : P513L7580S2O0.box = b := Option.some.inj (sourceP513L7580S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0032.rowP513L7580S2O0 p w inside
  · subst k
    have same : P513L7580S4O0.box = b := Option.some.inj (sourceP513L7580S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0032.rowP513L7580S4O0 p w inside
  · subst k
    have same : P513L7592S1O0.box = b := Option.some.inj (sourceP513L7592S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0032.rowP513L7592S1O0 p w inside
  · subst k
    have same : P513L7592S2O0.box = b := Option.some.inj (sourceP513L7592S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0032.rowP513L7592S2O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0513Block0032
