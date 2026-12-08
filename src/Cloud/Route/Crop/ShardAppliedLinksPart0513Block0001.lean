import Cloud.Route.Crop.AppliedLinksPart0513Block0001
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0513Block0001
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((513,977,0,0),P513L977S0O0.box),((513,977,1,0),P513L977S1O0.box),((513,977,3,0),P513L977S3O0.box),((513,1051,1,0),P513L1051S1O0.box),((513,1051,2,0),P513L1051S2O0.box),((513,1064,0,0),P513L1064S0O0.box),((513,1064,2,0),P513L1064S2O0.box),((513,2172,0,0),P513L2172S0O0.box),((513,2172,2,0),P513L2172S2O0.box),((513,2665,0,0),P513L2665S0O0.box),((513,2665,1,0),P513L2665S1O0.box),((513,2738,0,0),P513L2738S0O0.box),((513,2788,3,0),P513L2788S3O0.box),((513,2788,6,0),P513L2788S6O0.box),((513,2802,1,0),P513L2802S1O0.box),((513,2830,0,0),P513L2830S0O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP513L977S0O0 : source (513,977,0,0) = some P513L977S0O0.box := by decide +kernel
theorem sourceP513L977S1O0 : source (513,977,1,0) = some P513L977S1O0.box := by decide +kernel
theorem sourceP513L977S3O0 : source (513,977,3,0) = some P513L977S3O0.box := by decide +kernel
theorem sourceP513L1051S1O0 : source (513,1051,1,0) = some P513L1051S1O0.box := by decide +kernel
theorem sourceP513L1051S2O0 : source (513,1051,2,0) = some P513L1051S2O0.box := by decide +kernel
theorem sourceP513L1064S0O0 : source (513,1064,0,0) = some P513L1064S0O0.box := by decide +kernel
theorem sourceP513L1064S2O0 : source (513,1064,2,0) = some P513L1064S2O0.box := by decide +kernel
theorem sourceP513L2172S0O0 : source (513,2172,0,0) = some P513L2172S0O0.box := by decide +kernel
theorem sourceP513L2172S2O0 : source (513,2172,2,0) = some P513L2172S2O0.box := by decide +kernel
theorem sourceP513L2665S0O0 : source (513,2665,0,0) = some P513L2665S0O0.box := by decide +kernel
theorem sourceP513L2665S1O0 : source (513,2665,1,0) = some P513L2665S1O0.box := by decide +kernel
theorem sourceP513L2738S0O0 : source (513,2738,0,0) = some P513L2738S0O0.box := by decide +kernel
theorem sourceP513L2788S3O0 : source (513,2788,3,0) = some P513L2788S3O0.box := by decide +kernel
theorem sourceP513L2788S6O0 : source (513,2788,6,0) = some P513L2788S6O0.box := by decide +kernel
theorem sourceP513L2802S1O0 : source (513,2802,1,0) = some P513L2802S1O0.box := by decide +kernel
theorem sourceP513L2830S0O0 : source (513,2830,0,0) = some P513L2830S0O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (513,977,0,0) ∨ k = (513,977,1,0) ∨ k = (513,977,3,0) ∨ k = (513,1051,1,0) ∨ k = (513,1051,2,0) ∨ k = (513,1064,0,0) ∨ k = (513,1064,2,0) ∨ k = (513,2172,0,0) ∨ k = (513,2172,2,0) ∨ k = (513,2665,0,0) ∨ k = (513,2665,1,0) ∨ k = (513,2738,0,0) ∨ k = (513,2788,3,0) ∨ k = (513,2788,6,0) ∨ k = (513,2802,1,0) ∨ k = (513,2830,0,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0513.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P513L977S0O0.box = b := Option.some.inj (sourceP513L977S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0001.rowP513L977S0O0 p w inside
  · subst k
    have same : P513L977S1O0.box = b := Option.some.inj (sourceP513L977S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0001.rowP513L977S1O0 p w inside
  · subst k
    have same : P513L977S3O0.box = b := Option.some.inj (sourceP513L977S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0001.rowP513L977S3O0 p w inside
  · subst k
    have same : P513L1051S1O0.box = b := Option.some.inj (sourceP513L1051S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0001.rowP513L1051S1O0 p w inside
  · subst k
    have same : P513L1051S2O0.box = b := Option.some.inj (sourceP513L1051S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0001.rowP513L1051S2O0 p w inside
  · subst k
    have same : P513L1064S0O0.box = b := Option.some.inj (sourceP513L1064S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0001.rowP513L1064S0O0 p w inside
  · subst k
    have same : P513L1064S2O0.box = b := Option.some.inj (sourceP513L1064S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0001.rowP513L1064S2O0 p w inside
  · subst k
    have same : P513L2172S0O0.box = b := Option.some.inj (sourceP513L2172S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0001.rowP513L2172S0O0 p w inside
  · subst k
    have same : P513L2172S2O0.box = b := Option.some.inj (sourceP513L2172S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0001.rowP513L2172S2O0 p w inside
  · subst k
    have same : P513L2665S0O0.box = b := Option.some.inj (sourceP513L2665S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0001.rowP513L2665S0O0 p w inside
  · subst k
    have same : P513L2665S1O0.box = b := Option.some.inj (sourceP513L2665S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0001.rowP513L2665S1O0 p w inside
  · subst k
    have same : P513L2738S0O0.box = b := Option.some.inj (sourceP513L2738S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0001.rowP513L2738S0O0 p w inside
  · subst k
    have same : P513L2788S3O0.box = b := Option.some.inj (sourceP513L2788S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0001.rowP513L2788S3O0 p w inside
  · subst k
    have same : P513L2788S6O0.box = b := Option.some.inj (sourceP513L2788S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0001.rowP513L2788S6O0 p w inside
  · subst k
    have same : P513L2802S1O0.box = b := Option.some.inj (sourceP513L2802S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0001.rowP513L2802S1O0 p w inside
  · subst k
    have same : P513L2830S0O0.box = b := Option.some.inj (sourceP513L2830S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0001.rowP513L2830S0O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0513Block0001
