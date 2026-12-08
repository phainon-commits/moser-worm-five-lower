import Cloud.Route.Crop.AppliedLinksPart0513Block0025
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0513Block0025
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((513,6885,0,0),P513L6885S0O0.box),((513,6885,1,0),P513L6885S1O0.box),((513,6885,2,0),P513L6885S2O0.box),((513,6885,3,0),P513L6885S3O0.box),((513,6885,4,0),P513L6885S4O0.box),((513,6885,5,0),P513L6885S5O0.box),((513,6886,0,0),P513L6886S0O0.box),((513,6886,1,0),P513L6886S1O0.box),((513,6886,2,0),P513L6886S2O0.box),((513,6886,3,0),P513L6886S3O0.box),((513,6886,4,0),P513L6886S4O0.box),((513,6888,0,0),P513L6888S0O0.box),((513,6888,1,0),P513L6888S1O0.box),((513,6888,2,0),P513L6888S2O0.box),((513,6888,3,0),P513L6888S3O0.box),((513,6889,0,0),P513L6889S0O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP513L6885S0O0 : source (513,6885,0,0) = some P513L6885S0O0.box := by decide +kernel
theorem sourceP513L6885S1O0 : source (513,6885,1,0) = some P513L6885S1O0.box := by decide +kernel
theorem sourceP513L6885S2O0 : source (513,6885,2,0) = some P513L6885S2O0.box := by decide +kernel
theorem sourceP513L6885S3O0 : source (513,6885,3,0) = some P513L6885S3O0.box := by decide +kernel
theorem sourceP513L6885S4O0 : source (513,6885,4,0) = some P513L6885S4O0.box := by decide +kernel
theorem sourceP513L6885S5O0 : source (513,6885,5,0) = some P513L6885S5O0.box := by decide +kernel
theorem sourceP513L6886S0O0 : source (513,6886,0,0) = some P513L6886S0O0.box := by decide +kernel
theorem sourceP513L6886S1O0 : source (513,6886,1,0) = some P513L6886S1O0.box := by decide +kernel
theorem sourceP513L6886S2O0 : source (513,6886,2,0) = some P513L6886S2O0.box := by decide +kernel
theorem sourceP513L6886S3O0 : source (513,6886,3,0) = some P513L6886S3O0.box := by decide +kernel
theorem sourceP513L6886S4O0 : source (513,6886,4,0) = some P513L6886S4O0.box := by decide +kernel
theorem sourceP513L6888S0O0 : source (513,6888,0,0) = some P513L6888S0O0.box := by decide +kernel
theorem sourceP513L6888S1O0 : source (513,6888,1,0) = some P513L6888S1O0.box := by decide +kernel
theorem sourceP513L6888S2O0 : source (513,6888,2,0) = some P513L6888S2O0.box := by decide +kernel
theorem sourceP513L6888S3O0 : source (513,6888,3,0) = some P513L6888S3O0.box := by decide +kernel
theorem sourceP513L6889S0O0 : source (513,6889,0,0) = some P513L6889S0O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (513,6885,0,0) ∨ k = (513,6885,1,0) ∨ k = (513,6885,2,0) ∨ k = (513,6885,3,0) ∨ k = (513,6885,4,0) ∨ k = (513,6885,5,0) ∨ k = (513,6886,0,0) ∨ k = (513,6886,1,0) ∨ k = (513,6886,2,0) ∨ k = (513,6886,3,0) ∨ k = (513,6886,4,0) ∨ k = (513,6888,0,0) ∨ k = (513,6888,1,0) ∨ k = (513,6888,2,0) ∨ k = (513,6888,3,0) ∨ k = (513,6889,0,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0513.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P513L6885S0O0.box = b := Option.some.inj (sourceP513L6885S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0025.rowP513L6885S0O0 p w inside
  · subst k
    have same : P513L6885S1O0.box = b := Option.some.inj (sourceP513L6885S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0025.rowP513L6885S1O0 p w inside
  · subst k
    have same : P513L6885S2O0.box = b := Option.some.inj (sourceP513L6885S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0025.rowP513L6885S2O0 p w inside
  · subst k
    have same : P513L6885S3O0.box = b := Option.some.inj (sourceP513L6885S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0025.rowP513L6885S3O0 p w inside
  · subst k
    have same : P513L6885S4O0.box = b := Option.some.inj (sourceP513L6885S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0025.rowP513L6885S4O0 p w inside
  · subst k
    have same : P513L6885S5O0.box = b := Option.some.inj (sourceP513L6885S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0025.rowP513L6885S5O0 p w inside
  · subst k
    have same : P513L6886S0O0.box = b := Option.some.inj (sourceP513L6886S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0025.rowP513L6886S0O0 p w inside
  · subst k
    have same : P513L6886S1O0.box = b := Option.some.inj (sourceP513L6886S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0025.rowP513L6886S1O0 p w inside
  · subst k
    have same : P513L6886S2O0.box = b := Option.some.inj (sourceP513L6886S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0025.rowP513L6886S2O0 p w inside
  · subst k
    have same : P513L6886S3O0.box = b := Option.some.inj (sourceP513L6886S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0025.rowP513L6886S3O0 p w inside
  · subst k
    have same : P513L6886S4O0.box = b := Option.some.inj (sourceP513L6886S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0025.rowP513L6886S4O0 p w inside
  · subst k
    have same : P513L6888S0O0.box = b := Option.some.inj (sourceP513L6888S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0025.rowP513L6888S0O0 p w inside
  · subst k
    have same : P513L6888S1O0.box = b := Option.some.inj (sourceP513L6888S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0025.rowP513L6888S1O0 p w inside
  · subst k
    have same : P513L6888S2O0.box = b := Option.some.inj (sourceP513L6888S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0025.rowP513L6888S2O0 p w inside
  · subst k
    have same : P513L6888S3O0.box = b := Option.some.inj (sourceP513L6888S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0025.rowP513L6888S3O0 p w inside
  · subst k
    have same : P513L6889S0O0.box = b := Option.some.inj (sourceP513L6889S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0025.rowP513L6889S0O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0513Block0025
