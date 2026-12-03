import Cloud.Route.Crop.AppliedLinksPart0513Block0047
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0513Block0047
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((513,9636,10,0),P513L9636S10O0.box),((513,9636,11,0),P513L9636S11O0.box),((513,9636,13,0),P513L9636S13O0.box),((513,9638,0,0),P513L9638S0O0.box),((513,9638,2,0),P513L9638S2O0.box),((513,9638,3,0),P513L9638S3O0.box),((513,9642,0,0),P513L9642S0O0.box),((513,9643,0,0),P513L9643S0O0.box),((513,9644,0,0),P513L9644S0O0.box),((513,9644,11,0),P513L9644S11O0.box),((513,9644,12,0),P513L9644S12O0.box),((513,9646,0,0),P513L9646S0O0.box),((513,9646,3,0),P513L9646S3O0.box),((513,9652,0,0),P513L9652S0O0.box),((513,9652,2,0),P513L9652S2O0.box),((513,9652,9,0),P513L9652S9O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP513L9636S10O0 : source (513,9636,10,0) = some P513L9636S10O0.box := by decide +kernel
theorem sourceP513L9636S11O0 : source (513,9636,11,0) = some P513L9636S11O0.box := by decide +kernel
theorem sourceP513L9636S13O0 : source (513,9636,13,0) = some P513L9636S13O0.box := by decide +kernel
theorem sourceP513L9638S0O0 : source (513,9638,0,0) = some P513L9638S0O0.box := by decide +kernel
theorem sourceP513L9638S2O0 : source (513,9638,2,0) = some P513L9638S2O0.box := by decide +kernel
theorem sourceP513L9638S3O0 : source (513,9638,3,0) = some P513L9638S3O0.box := by decide +kernel
theorem sourceP513L9642S0O0 : source (513,9642,0,0) = some P513L9642S0O0.box := by decide +kernel
theorem sourceP513L9643S0O0 : source (513,9643,0,0) = some P513L9643S0O0.box := by decide +kernel
theorem sourceP513L9644S0O0 : source (513,9644,0,0) = some P513L9644S0O0.box := by decide +kernel
theorem sourceP513L9644S11O0 : source (513,9644,11,0) = some P513L9644S11O0.box := by decide +kernel
theorem sourceP513L9644S12O0 : source (513,9644,12,0) = some P513L9644S12O0.box := by decide +kernel
theorem sourceP513L9646S0O0 : source (513,9646,0,0) = some P513L9646S0O0.box := by decide +kernel
theorem sourceP513L9646S3O0 : source (513,9646,3,0) = some P513L9646S3O0.box := by decide +kernel
theorem sourceP513L9652S0O0 : source (513,9652,0,0) = some P513L9652S0O0.box := by decide +kernel
theorem sourceP513L9652S2O0 : source (513,9652,2,0) = some P513L9652S2O0.box := by decide +kernel
theorem sourceP513L9652S9O0 : source (513,9652,9,0) = some P513L9652S9O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (513,9636,10,0) ∨ k = (513,9636,11,0) ∨ k = (513,9636,13,0) ∨ k = (513,9638,0,0) ∨ k = (513,9638,2,0) ∨ k = (513,9638,3,0) ∨ k = (513,9642,0,0) ∨ k = (513,9643,0,0) ∨ k = (513,9644,0,0) ∨ k = (513,9644,11,0) ∨ k = (513,9644,12,0) ∨ k = (513,9646,0,0) ∨ k = (513,9646,3,0) ∨ k = (513,9652,0,0) ∨ k = (513,9652,2,0) ∨ k = (513,9652,9,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0513.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P513L9636S10O0.box = b := Option.some.inj (sourceP513L9636S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0047.rowP513L9636S10O0 p w inside
  · subst k
    have same : P513L9636S11O0.box = b := Option.some.inj (sourceP513L9636S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0047.rowP513L9636S11O0 p w inside
  · subst k
    have same : P513L9636S13O0.box = b := Option.some.inj (sourceP513L9636S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0047.rowP513L9636S13O0 p w inside
  · subst k
    have same : P513L9638S0O0.box = b := Option.some.inj (sourceP513L9638S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0047.rowP513L9638S0O0 p w inside
  · subst k
    have same : P513L9638S2O0.box = b := Option.some.inj (sourceP513L9638S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0047.rowP513L9638S2O0 p w inside
  · subst k
    have same : P513L9638S3O0.box = b := Option.some.inj (sourceP513L9638S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0047.rowP513L9638S3O0 p w inside
  · subst k
    have same : P513L9642S0O0.box = b := Option.some.inj (sourceP513L9642S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0047.rowP513L9642S0O0 p w inside
  · subst k
    have same : P513L9643S0O0.box = b := Option.some.inj (sourceP513L9643S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0047.rowP513L9643S0O0 p w inside
  · subst k
    have same : P513L9644S0O0.box = b := Option.some.inj (sourceP513L9644S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0047.rowP513L9644S0O0 p w inside
  · subst k
    have same : P513L9644S11O0.box = b := Option.some.inj (sourceP513L9644S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0047.rowP513L9644S11O0 p w inside
  · subst k
    have same : P513L9644S12O0.box = b := Option.some.inj (sourceP513L9644S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0047.rowP513L9644S12O0 p w inside
  · subst k
    have same : P513L9646S0O0.box = b := Option.some.inj (sourceP513L9646S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0047.rowP513L9646S0O0 p w inside
  · subst k
    have same : P513L9646S3O0.box = b := Option.some.inj (sourceP513L9646S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0047.rowP513L9646S3O0 p w inside
  · subst k
    have same : P513L9652S0O0.box = b := Option.some.inj (sourceP513L9652S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0047.rowP513L9652S0O0 p w inside
  · subst k
    have same : P513L9652S2O0.box = b := Option.some.inj (sourceP513L9652S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0047.rowP513L9652S2O0 p w inside
  · subst k
    have same : P513L9652S9O0.box = b := Option.some.inj (sourceP513L9652S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0047.rowP513L9652S9O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0513Block0047
