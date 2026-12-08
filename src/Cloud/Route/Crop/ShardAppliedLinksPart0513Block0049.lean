import Cloud.Route.Crop.AppliedLinksPart0513Block0049
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0513Block0049
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((513,9656,7,0),P513L9656S7O0.box),((513,9657,0,0),P513L9657S0O0.box),((513,9657,1,0),P513L9657S1O0.box),((513,9724,2,0),P513L9724S2O0.box),((513,9861,0,0),P513L9861S0O0.box),((513,9959,3,0),P513L9959S3O0.box),((513,9959,9,0),P513L9959S9O0.box),((513,9973,1,0),P513L9973S1O0.box),((513,9973,2,0),P513L9973S2O0.box),((513,9973,3,0),P513L9973S3O0.box),((513,9973,4,0),P513L9973S4O0.box),((513,9973,7,0),P513L9973S7O0.box),((513,10143,2,0),P513L10143S2O0.box),((513,10169,15,0),P513L10169S15O0.box),((513,10169,25,0),P513L10169S25O0.box),((513,10199,3,0),P513L10199S3O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP513L9656S7O0 : source (513,9656,7,0) = some P513L9656S7O0.box := by decide +kernel
theorem sourceP513L9657S0O0 : source (513,9657,0,0) = some P513L9657S0O0.box := by decide +kernel
theorem sourceP513L9657S1O0 : source (513,9657,1,0) = some P513L9657S1O0.box := by decide +kernel
theorem sourceP513L9724S2O0 : source (513,9724,2,0) = some P513L9724S2O0.box := by decide +kernel
theorem sourceP513L9861S0O0 : source (513,9861,0,0) = some P513L9861S0O0.box := by decide +kernel
theorem sourceP513L9959S3O0 : source (513,9959,3,0) = some P513L9959S3O0.box := by decide +kernel
theorem sourceP513L9959S9O0 : source (513,9959,9,0) = some P513L9959S9O0.box := by decide +kernel
theorem sourceP513L9973S1O0 : source (513,9973,1,0) = some P513L9973S1O0.box := by decide +kernel
theorem sourceP513L9973S2O0 : source (513,9973,2,0) = some P513L9973S2O0.box := by decide +kernel
theorem sourceP513L9973S3O0 : source (513,9973,3,0) = some P513L9973S3O0.box := by decide +kernel
theorem sourceP513L9973S4O0 : source (513,9973,4,0) = some P513L9973S4O0.box := by decide +kernel
theorem sourceP513L9973S7O0 : source (513,9973,7,0) = some P513L9973S7O0.box := by decide +kernel
theorem sourceP513L10143S2O0 : source (513,10143,2,0) = some P513L10143S2O0.box := by decide +kernel
theorem sourceP513L10169S15O0 : source (513,10169,15,0) = some P513L10169S15O0.box := by decide +kernel
theorem sourceP513L10169S25O0 : source (513,10169,25,0) = some P513L10169S25O0.box := by decide +kernel
theorem sourceP513L10199S3O0 : source (513,10199,3,0) = some P513L10199S3O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (513,9656,7,0) ∨ k = (513,9657,0,0) ∨ k = (513,9657,1,0) ∨ k = (513,9724,2,0) ∨ k = (513,9861,0,0) ∨ k = (513,9959,3,0) ∨ k = (513,9959,9,0) ∨ k = (513,9973,1,0) ∨ k = (513,9973,2,0) ∨ k = (513,9973,3,0) ∨ k = (513,9973,4,0) ∨ k = (513,9973,7,0) ∨ k = (513,10143,2,0) ∨ k = (513,10169,15,0) ∨ k = (513,10169,25,0) ∨ k = (513,10199,3,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0513.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P513L9656S7O0.box = b := Option.some.inj (sourceP513L9656S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0049.rowP513L9656S7O0 p w inside
  · subst k
    have same : P513L9657S0O0.box = b := Option.some.inj (sourceP513L9657S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0049.rowP513L9657S0O0 p w inside
  · subst k
    have same : P513L9657S1O0.box = b := Option.some.inj (sourceP513L9657S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0049.rowP513L9657S1O0 p w inside
  · subst k
    have same : P513L9724S2O0.box = b := Option.some.inj (sourceP513L9724S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0049.rowP513L9724S2O0 p w inside
  · subst k
    have same : P513L9861S0O0.box = b := Option.some.inj (sourceP513L9861S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0049.rowP513L9861S0O0 p w inside
  · subst k
    have same : P513L9959S3O0.box = b := Option.some.inj (sourceP513L9959S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0049.rowP513L9959S3O0 p w inside
  · subst k
    have same : P513L9959S9O0.box = b := Option.some.inj (sourceP513L9959S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0049.rowP513L9959S9O0 p w inside
  · subst k
    have same : P513L9973S1O0.box = b := Option.some.inj (sourceP513L9973S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0049.rowP513L9973S1O0 p w inside
  · subst k
    have same : P513L9973S2O0.box = b := Option.some.inj (sourceP513L9973S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0049.rowP513L9973S2O0 p w inside
  · subst k
    have same : P513L9973S3O0.box = b := Option.some.inj (sourceP513L9973S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0049.rowP513L9973S3O0 p w inside
  · subst k
    have same : P513L9973S4O0.box = b := Option.some.inj (sourceP513L9973S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0049.rowP513L9973S4O0 p w inside
  · subst k
    have same : P513L9973S7O0.box = b := Option.some.inj (sourceP513L9973S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0049.rowP513L9973S7O0 p w inside
  · subst k
    have same : P513L10143S2O0.box = b := Option.some.inj (sourceP513L10143S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0049.rowP513L10143S2O0 p w inside
  · subst k
    have same : P513L10169S15O0.box = b := Option.some.inj (sourceP513L10169S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0049.rowP513L10169S15O0 p w inside
  · subst k
    have same : P513L10169S25O0.box = b := Option.some.inj (sourceP513L10169S25O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0049.rowP513L10169S25O0 p w inside
  · subst k
    have same : P513L10199S3O0.box = b := Option.some.inj (sourceP513L10199S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0049.rowP513L10199S3O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0513Block0049
