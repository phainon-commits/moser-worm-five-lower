import Cloud.Route.Crop.AppliedLinksPart0513Block0030
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0513Block0030
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((513,7373,0,0),P513L7373S0O0.box),((513,7385,0,0),P513L7385S0O0.box),((513,7386,0,0),P513L7386S0O0.box),((513,7386,1,0),P513L7386S1O0.box),((513,7422,1,0),P513L7422S1O0.box),((513,7423,1,0),P513L7423S1O0.box),((513,7424,0,0),P513L7424S0O0.box),((513,7424,1,0),P513L7424S1O0.box),((513,7425,0,0),P513L7425S0O0.box),((513,7425,1,0),P513L7425S1O0.box),((513,7429,2,0),P513L7429S2O0.box),((513,7429,5,0),P513L7429S5O0.box),((513,7442,3,0),P513L7442S3O0.box),((513,7442,7,0),P513L7442S7O0.box),((513,7455,0,0),P513L7455S0O0.box),((513,7473,0,0),P513L7473S0O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP513L7373S0O0 : source (513,7373,0,0) = some P513L7373S0O0.box := by decide +kernel
theorem sourceP513L7385S0O0 : source (513,7385,0,0) = some P513L7385S0O0.box := by decide +kernel
theorem sourceP513L7386S0O0 : source (513,7386,0,0) = some P513L7386S0O0.box := by decide +kernel
theorem sourceP513L7386S1O0 : source (513,7386,1,0) = some P513L7386S1O0.box := by decide +kernel
theorem sourceP513L7422S1O0 : source (513,7422,1,0) = some P513L7422S1O0.box := by decide +kernel
theorem sourceP513L7423S1O0 : source (513,7423,1,0) = some P513L7423S1O0.box := by decide +kernel
theorem sourceP513L7424S0O0 : source (513,7424,0,0) = some P513L7424S0O0.box := by decide +kernel
theorem sourceP513L7424S1O0 : source (513,7424,1,0) = some P513L7424S1O0.box := by decide +kernel
theorem sourceP513L7425S0O0 : source (513,7425,0,0) = some P513L7425S0O0.box := by decide +kernel
theorem sourceP513L7425S1O0 : source (513,7425,1,0) = some P513L7425S1O0.box := by decide +kernel
theorem sourceP513L7429S2O0 : source (513,7429,2,0) = some P513L7429S2O0.box := by decide +kernel
theorem sourceP513L7429S5O0 : source (513,7429,5,0) = some P513L7429S5O0.box := by decide +kernel
theorem sourceP513L7442S3O0 : source (513,7442,3,0) = some P513L7442S3O0.box := by decide +kernel
theorem sourceP513L7442S7O0 : source (513,7442,7,0) = some P513L7442S7O0.box := by decide +kernel
theorem sourceP513L7455S0O0 : source (513,7455,0,0) = some P513L7455S0O0.box := by decide +kernel
theorem sourceP513L7473S0O0 : source (513,7473,0,0) = some P513L7473S0O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (513,7373,0,0) ∨ k = (513,7385,0,0) ∨ k = (513,7386,0,0) ∨ k = (513,7386,1,0) ∨ k = (513,7422,1,0) ∨ k = (513,7423,1,0) ∨ k = (513,7424,0,0) ∨ k = (513,7424,1,0) ∨ k = (513,7425,0,0) ∨ k = (513,7425,1,0) ∨ k = (513,7429,2,0) ∨ k = (513,7429,5,0) ∨ k = (513,7442,3,0) ∨ k = (513,7442,7,0) ∨ k = (513,7455,0,0) ∨ k = (513,7473,0,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0513.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P513L7373S0O0.box = b := Option.some.inj (sourceP513L7373S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0030.rowP513L7373S0O0 p w inside
  · subst k
    have same : P513L7385S0O0.box = b := Option.some.inj (sourceP513L7385S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0030.rowP513L7385S0O0 p w inside
  · subst k
    have same : P513L7386S0O0.box = b := Option.some.inj (sourceP513L7386S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0030.rowP513L7386S0O0 p w inside
  · subst k
    have same : P513L7386S1O0.box = b := Option.some.inj (sourceP513L7386S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0030.rowP513L7386S1O0 p w inside
  · subst k
    have same : P513L7422S1O0.box = b := Option.some.inj (sourceP513L7422S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0030.rowP513L7422S1O0 p w inside
  · subst k
    have same : P513L7423S1O0.box = b := Option.some.inj (sourceP513L7423S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0030.rowP513L7423S1O0 p w inside
  · subst k
    have same : P513L7424S0O0.box = b := Option.some.inj (sourceP513L7424S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0030.rowP513L7424S0O0 p w inside
  · subst k
    have same : P513L7424S1O0.box = b := Option.some.inj (sourceP513L7424S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0030.rowP513L7424S1O0 p w inside
  · subst k
    have same : P513L7425S0O0.box = b := Option.some.inj (sourceP513L7425S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0030.rowP513L7425S0O0 p w inside
  · subst k
    have same : P513L7425S1O0.box = b := Option.some.inj (sourceP513L7425S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0030.rowP513L7425S1O0 p w inside
  · subst k
    have same : P513L7429S2O0.box = b := Option.some.inj (sourceP513L7429S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0030.rowP513L7429S2O0 p w inside
  · subst k
    have same : P513L7429S5O0.box = b := Option.some.inj (sourceP513L7429S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0030.rowP513L7429S5O0 p w inside
  · subst k
    have same : P513L7442S3O0.box = b := Option.some.inj (sourceP513L7442S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0030.rowP513L7442S3O0 p w inside
  · subst k
    have same : P513L7442S7O0.box = b := Option.some.inj (sourceP513L7442S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0030.rowP513L7442S7O0 p w inside
  · subst k
    have same : P513L7455S0O0.box = b := Option.some.inj (sourceP513L7455S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0030.rowP513L7455S0O0 p w inside
  · subst k
    have same : P513L7473S0O0.box = b := Option.some.inj (sourceP513L7473S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0030.rowP513L7473S0O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0513Block0030
