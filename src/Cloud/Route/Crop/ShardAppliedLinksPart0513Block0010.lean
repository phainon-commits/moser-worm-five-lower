import Cloud.Route.Crop.AppliedLinksPart0513Block0010
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0513Block0010
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((513,4211,0,0),P513L4211S0O0.box),((513,4211,1,0),P513L4211S1O0.box),((513,4211,3,0),P513L4211S3O0.box),((513,4212,3,0),P513L4212S3O0.box),((513,4212,6,0),P513L4212S6O0.box),((513,4212,14,0),P513L4212S14O0.box),((513,4213,0,0),P513L4213S0O0.box),((513,4213,1,0),P513L4213S1O0.box),((513,4213,9,0),P513L4213S9O0.box),((513,4213,10,0),P513L4213S10O0.box),((513,4214,3,0),P513L4214S3O0.box),((513,4214,7,0),P513L4214S7O0.box),((513,4214,16,0),P513L4214S16O0.box),((513,4259,2,0),P513L4259S2O0.box),((513,4320,1,0),P513L4320S1O0.box),((513,4350,3,0),P513L4350S3O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP513L4211S0O0 : source (513,4211,0,0) = some P513L4211S0O0.box := by decide +kernel
theorem sourceP513L4211S1O0 : source (513,4211,1,0) = some P513L4211S1O0.box := by decide +kernel
theorem sourceP513L4211S3O0 : source (513,4211,3,0) = some P513L4211S3O0.box := by decide +kernel
theorem sourceP513L4212S3O0 : source (513,4212,3,0) = some P513L4212S3O0.box := by decide +kernel
theorem sourceP513L4212S6O0 : source (513,4212,6,0) = some P513L4212S6O0.box := by decide +kernel
theorem sourceP513L4212S14O0 : source (513,4212,14,0) = some P513L4212S14O0.box := by decide +kernel
theorem sourceP513L4213S0O0 : source (513,4213,0,0) = some P513L4213S0O0.box := by decide +kernel
theorem sourceP513L4213S1O0 : source (513,4213,1,0) = some P513L4213S1O0.box := by decide +kernel
theorem sourceP513L4213S9O0 : source (513,4213,9,0) = some P513L4213S9O0.box := by decide +kernel
theorem sourceP513L4213S10O0 : source (513,4213,10,0) = some P513L4213S10O0.box := by decide +kernel
theorem sourceP513L4214S3O0 : source (513,4214,3,0) = some P513L4214S3O0.box := by decide +kernel
theorem sourceP513L4214S7O0 : source (513,4214,7,0) = some P513L4214S7O0.box := by decide +kernel
theorem sourceP513L4214S16O0 : source (513,4214,16,0) = some P513L4214S16O0.box := by decide +kernel
theorem sourceP513L4259S2O0 : source (513,4259,2,0) = some P513L4259S2O0.box := by decide +kernel
theorem sourceP513L4320S1O0 : source (513,4320,1,0) = some P513L4320S1O0.box := by decide +kernel
theorem sourceP513L4350S3O0 : source (513,4350,3,0) = some P513L4350S3O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (513,4211,0,0) ∨ k = (513,4211,1,0) ∨ k = (513,4211,3,0) ∨ k = (513,4212,3,0) ∨ k = (513,4212,6,0) ∨ k = (513,4212,14,0) ∨ k = (513,4213,0,0) ∨ k = (513,4213,1,0) ∨ k = (513,4213,9,0) ∨ k = (513,4213,10,0) ∨ k = (513,4214,3,0) ∨ k = (513,4214,7,0) ∨ k = (513,4214,16,0) ∨ k = (513,4259,2,0) ∨ k = (513,4320,1,0) ∨ k = (513,4350,3,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0513.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P513L4211S0O0.box = b := Option.some.inj (sourceP513L4211S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0010.rowP513L4211S0O0 p w inside
  · subst k
    have same : P513L4211S1O0.box = b := Option.some.inj (sourceP513L4211S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0010.rowP513L4211S1O0 p w inside
  · subst k
    have same : P513L4211S3O0.box = b := Option.some.inj (sourceP513L4211S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0010.rowP513L4211S3O0 p w inside
  · subst k
    have same : P513L4212S3O0.box = b := Option.some.inj (sourceP513L4212S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0010.rowP513L4212S3O0 p w inside
  · subst k
    have same : P513L4212S6O0.box = b := Option.some.inj (sourceP513L4212S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0010.rowP513L4212S6O0 p w inside
  · subst k
    have same : P513L4212S14O0.box = b := Option.some.inj (sourceP513L4212S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0010.rowP513L4212S14O0 p w inside
  · subst k
    have same : P513L4213S0O0.box = b := Option.some.inj (sourceP513L4213S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0010.rowP513L4213S0O0 p w inside
  · subst k
    have same : P513L4213S1O0.box = b := Option.some.inj (sourceP513L4213S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0010.rowP513L4213S1O0 p w inside
  · subst k
    have same : P513L4213S9O0.box = b := Option.some.inj (sourceP513L4213S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0010.rowP513L4213S9O0 p w inside
  · subst k
    have same : P513L4213S10O0.box = b := Option.some.inj (sourceP513L4213S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0010.rowP513L4213S10O0 p w inside
  · subst k
    have same : P513L4214S3O0.box = b := Option.some.inj (sourceP513L4214S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0010.rowP513L4214S3O0 p w inside
  · subst k
    have same : P513L4214S7O0.box = b := Option.some.inj (sourceP513L4214S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0010.rowP513L4214S7O0 p w inside
  · subst k
    have same : P513L4214S16O0.box = b := Option.some.inj (sourceP513L4214S16O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0010.rowP513L4214S16O0 p w inside
  · subst k
    have same : P513L4259S2O0.box = b := Option.some.inj (sourceP513L4259S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0010.rowP513L4259S2O0 p w inside
  · subst k
    have same : P513L4320S1O0.box = b := Option.some.inj (sourceP513L4320S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0010.rowP513L4320S1O0 p w inside
  · subst k
    have same : P513L4350S3O0.box = b := Option.some.inj (sourceP513L4350S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0010.rowP513L4350S3O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0513Block0010
