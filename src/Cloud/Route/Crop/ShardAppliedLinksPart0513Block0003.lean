import Cloud.Route.Crop.AppliedLinksPart0513Block0003
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0513Block0003
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((513,2972,1,0),P513L2972S1O0.box),((513,2973,1,0),P513L2973S1O0.box),((513,2973,3,0),P513L2973S3O0.box),((513,2974,0,0),P513L2974S0O0.box),((513,2974,1,0),P513L2974S1O0.box),((513,2974,2,0),P513L2974S2O0.box),((513,2979,0,0),P513L2979S0O0.box),((513,2980,0,0),P513L2980S0O0.box),((513,2980,1,0),P513L2980S1O0.box),((513,2981,0,0),P513L2981S0O0.box),((513,2982,0,0),P513L2982S0O0.box),((513,2982,3,0),P513L2982S3O0.box),((513,2982,4,0),P513L2982S4O0.box),((513,2984,0,0),P513L2984S0O0.box),((513,2984,1,0),P513L2984S1O0.box),((513,2984,2,0),P513L2984S2O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP513L2972S1O0 : source (513,2972,1,0) = some P513L2972S1O0.box := by decide +kernel
theorem sourceP513L2973S1O0 : source (513,2973,1,0) = some P513L2973S1O0.box := by decide +kernel
theorem sourceP513L2973S3O0 : source (513,2973,3,0) = some P513L2973S3O0.box := by decide +kernel
theorem sourceP513L2974S0O0 : source (513,2974,0,0) = some P513L2974S0O0.box := by decide +kernel
theorem sourceP513L2974S1O0 : source (513,2974,1,0) = some P513L2974S1O0.box := by decide +kernel
theorem sourceP513L2974S2O0 : source (513,2974,2,0) = some P513L2974S2O0.box := by decide +kernel
theorem sourceP513L2979S0O0 : source (513,2979,0,0) = some P513L2979S0O0.box := by decide +kernel
theorem sourceP513L2980S0O0 : source (513,2980,0,0) = some P513L2980S0O0.box := by decide +kernel
theorem sourceP513L2980S1O0 : source (513,2980,1,0) = some P513L2980S1O0.box := by decide +kernel
theorem sourceP513L2981S0O0 : source (513,2981,0,0) = some P513L2981S0O0.box := by decide +kernel
theorem sourceP513L2982S0O0 : source (513,2982,0,0) = some P513L2982S0O0.box := by decide +kernel
theorem sourceP513L2982S3O0 : source (513,2982,3,0) = some P513L2982S3O0.box := by decide +kernel
theorem sourceP513L2982S4O0 : source (513,2982,4,0) = some P513L2982S4O0.box := by decide +kernel
theorem sourceP513L2984S0O0 : source (513,2984,0,0) = some P513L2984S0O0.box := by decide +kernel
theorem sourceP513L2984S1O0 : source (513,2984,1,0) = some P513L2984S1O0.box := by decide +kernel
theorem sourceP513L2984S2O0 : source (513,2984,2,0) = some P513L2984S2O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (513,2972,1,0) ∨ k = (513,2973,1,0) ∨ k = (513,2973,3,0) ∨ k = (513,2974,0,0) ∨ k = (513,2974,1,0) ∨ k = (513,2974,2,0) ∨ k = (513,2979,0,0) ∨ k = (513,2980,0,0) ∨ k = (513,2980,1,0) ∨ k = (513,2981,0,0) ∨ k = (513,2982,0,0) ∨ k = (513,2982,3,0) ∨ k = (513,2982,4,0) ∨ k = (513,2984,0,0) ∨ k = (513,2984,1,0) ∨ k = (513,2984,2,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0513.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P513L2972S1O0.box = b := Option.some.inj (sourceP513L2972S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0003.rowP513L2972S1O0 p w inside
  · subst k
    have same : P513L2973S1O0.box = b := Option.some.inj (sourceP513L2973S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0003.rowP513L2973S1O0 p w inside
  · subst k
    have same : P513L2973S3O0.box = b := Option.some.inj (sourceP513L2973S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0003.rowP513L2973S3O0 p w inside
  · subst k
    have same : P513L2974S0O0.box = b := Option.some.inj (sourceP513L2974S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0003.rowP513L2974S0O0 p w inside
  · subst k
    have same : P513L2974S1O0.box = b := Option.some.inj (sourceP513L2974S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0003.rowP513L2974S1O0 p w inside
  · subst k
    have same : P513L2974S2O0.box = b := Option.some.inj (sourceP513L2974S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0003.rowP513L2974S2O0 p w inside
  · subst k
    have same : P513L2979S0O0.box = b := Option.some.inj (sourceP513L2979S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0003.rowP513L2979S0O0 p w inside
  · subst k
    have same : P513L2980S0O0.box = b := Option.some.inj (sourceP513L2980S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0003.rowP513L2980S0O0 p w inside
  · subst k
    have same : P513L2980S1O0.box = b := Option.some.inj (sourceP513L2980S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0003.rowP513L2980S1O0 p w inside
  · subst k
    have same : P513L2981S0O0.box = b := Option.some.inj (sourceP513L2981S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0003.rowP513L2981S0O0 p w inside
  · subst k
    have same : P513L2982S0O0.box = b := Option.some.inj (sourceP513L2982S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0003.rowP513L2982S0O0 p w inside
  · subst k
    have same : P513L2982S3O0.box = b := Option.some.inj (sourceP513L2982S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0003.rowP513L2982S3O0 p w inside
  · subst k
    have same : P513L2982S4O0.box = b := Option.some.inj (sourceP513L2982S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0003.rowP513L2982S4O0 p w inside
  · subst k
    have same : P513L2984S0O0.box = b := Option.some.inj (sourceP513L2984S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0003.rowP513L2984S0O0 p w inside
  · subst k
    have same : P513L2984S1O0.box = b := Option.some.inj (sourceP513L2984S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0003.rowP513L2984S1O0 p w inside
  · subst k
    have same : P513L2984S2O0.box = b := Option.some.inj (sourceP513L2984S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0003.rowP513L2984S2O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0513Block0003
