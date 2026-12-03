import Cloud.Route.Crop.AppliedLinksPart0513Block0031
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0513Block0031
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((513,7474,3,0),P513L7474S3O0.box),((513,7474,4,0),P513L7474S4O0.box),((513,7474,5,0),P513L7474S5O0.box),((513,7477,0,0),P513L7477S0O0.box),((513,7477,1,0),P513L7477S1O0.box),((513,7477,2,0),P513L7477S2O0.box),((513,7477,3,0),P513L7477S3O0.box),((513,7477,4,0),P513L7477S4O0.box),((513,7481,3,0),P513L7481S3O0.box),((513,7482,4,0),P513L7482S4O0.box),((513,7492,0,0),P513L7492S0O0.box),((513,7492,1,0),P513L7492S1O0.box),((513,7495,0,0),P513L7495S0O0.box),((513,7509,0,0),P513L7509S0O0.box),((513,7509,1,0),P513L7509S1O0.box),((513,7524,0,0),P513L7524S0O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP513L7474S3O0 : source (513,7474,3,0) = some P513L7474S3O0.box := by decide +kernel
theorem sourceP513L7474S4O0 : source (513,7474,4,0) = some P513L7474S4O0.box := by decide +kernel
theorem sourceP513L7474S5O0 : source (513,7474,5,0) = some P513L7474S5O0.box := by decide +kernel
theorem sourceP513L7477S0O0 : source (513,7477,0,0) = some P513L7477S0O0.box := by decide +kernel
theorem sourceP513L7477S1O0 : source (513,7477,1,0) = some P513L7477S1O0.box := by decide +kernel
theorem sourceP513L7477S2O0 : source (513,7477,2,0) = some P513L7477S2O0.box := by decide +kernel
theorem sourceP513L7477S3O0 : source (513,7477,3,0) = some P513L7477S3O0.box := by decide +kernel
theorem sourceP513L7477S4O0 : source (513,7477,4,0) = some P513L7477S4O0.box := by decide +kernel
theorem sourceP513L7481S3O0 : source (513,7481,3,0) = some P513L7481S3O0.box := by decide +kernel
theorem sourceP513L7482S4O0 : source (513,7482,4,0) = some P513L7482S4O0.box := by decide +kernel
theorem sourceP513L7492S0O0 : source (513,7492,0,0) = some P513L7492S0O0.box := by decide +kernel
theorem sourceP513L7492S1O0 : source (513,7492,1,0) = some P513L7492S1O0.box := by decide +kernel
theorem sourceP513L7495S0O0 : source (513,7495,0,0) = some P513L7495S0O0.box := by decide +kernel
theorem sourceP513L7509S0O0 : source (513,7509,0,0) = some P513L7509S0O0.box := by decide +kernel
theorem sourceP513L7509S1O0 : source (513,7509,1,0) = some P513L7509S1O0.box := by decide +kernel
theorem sourceP513L7524S0O0 : source (513,7524,0,0) = some P513L7524S0O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (513,7474,3,0) ∨ k = (513,7474,4,0) ∨ k = (513,7474,5,0) ∨ k = (513,7477,0,0) ∨ k = (513,7477,1,0) ∨ k = (513,7477,2,0) ∨ k = (513,7477,3,0) ∨ k = (513,7477,4,0) ∨ k = (513,7481,3,0) ∨ k = (513,7482,4,0) ∨ k = (513,7492,0,0) ∨ k = (513,7492,1,0) ∨ k = (513,7495,0,0) ∨ k = (513,7509,0,0) ∨ k = (513,7509,1,0) ∨ k = (513,7524,0,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0513.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P513L7474S3O0.box = b := Option.some.inj (sourceP513L7474S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0031.rowP513L7474S3O0 p w inside
  · subst k
    have same : P513L7474S4O0.box = b := Option.some.inj (sourceP513L7474S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0031.rowP513L7474S4O0 p w inside
  · subst k
    have same : P513L7474S5O0.box = b := Option.some.inj (sourceP513L7474S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0031.rowP513L7474S5O0 p w inside
  · subst k
    have same : P513L7477S0O0.box = b := Option.some.inj (sourceP513L7477S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0031.rowP513L7477S0O0 p w inside
  · subst k
    have same : P513L7477S1O0.box = b := Option.some.inj (sourceP513L7477S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0031.rowP513L7477S1O0 p w inside
  · subst k
    have same : P513L7477S2O0.box = b := Option.some.inj (sourceP513L7477S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0031.rowP513L7477S2O0 p w inside
  · subst k
    have same : P513L7477S3O0.box = b := Option.some.inj (sourceP513L7477S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0031.rowP513L7477S3O0 p w inside
  · subst k
    have same : P513L7477S4O0.box = b := Option.some.inj (sourceP513L7477S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0031.rowP513L7477S4O0 p w inside
  · subst k
    have same : P513L7481S3O0.box = b := Option.some.inj (sourceP513L7481S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0031.rowP513L7481S3O0 p w inside
  · subst k
    have same : P513L7482S4O0.box = b := Option.some.inj (sourceP513L7482S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0031.rowP513L7482S4O0 p w inside
  · subst k
    have same : P513L7492S0O0.box = b := Option.some.inj (sourceP513L7492S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0031.rowP513L7492S0O0 p w inside
  · subst k
    have same : P513L7492S1O0.box = b := Option.some.inj (sourceP513L7492S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0031.rowP513L7492S1O0 p w inside
  · subst k
    have same : P513L7495S0O0.box = b := Option.some.inj (sourceP513L7495S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0031.rowP513L7495S0O0 p w inside
  · subst k
    have same : P513L7509S0O0.box = b := Option.some.inj (sourceP513L7509S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0031.rowP513L7509S0O0 p w inside
  · subst k
    have same : P513L7509S1O0.box = b := Option.some.inj (sourceP513L7509S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0031.rowP513L7509S1O0 p w inside
  · subst k
    have same : P513L7524S0O0.box = b := Option.some.inj (sourceP513L7524S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0031.rowP513L7524S0O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0513Block0031
