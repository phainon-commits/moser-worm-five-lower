import Cloud.Route.Crop.AppliedLinksPart0513Block0004
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0513Block0004
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((513,3064,0,0),P513L3064S0O0.box),((513,3112,0,0),P513L3112S0O0.box),((513,3118,0,0),P513L3118S0O0.box),((513,3208,0,0),P513L3208S0O0.box),((513,3217,1,0),P513L3217S1O0.box),((513,3245,0,0),P513L3245S0O0.box),((513,3251,0,0),P513L3251S0O0.box),((513,3287,0,0),P513L3287S0O0.box),((513,3288,0,0),P513L3288S0O0.box),((513,3291,0,0),P513L3291S0O0.box),((513,3358,1,0),P513L3358S1O0.box),((513,3360,1,0),P513L3360S1O0.box),((513,3365,2,0),P513L3365S2O0.box),((513,3371,2,0),P513L3371S2O0.box),((513,3373,0,0),P513L3373S0O0.box),((513,3373,2,0),P513L3373S2O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP513L3064S0O0 : source (513,3064,0,0) = some P513L3064S0O0.box := by decide +kernel
theorem sourceP513L3112S0O0 : source (513,3112,0,0) = some P513L3112S0O0.box := by decide +kernel
theorem sourceP513L3118S0O0 : source (513,3118,0,0) = some P513L3118S0O0.box := by decide +kernel
theorem sourceP513L3208S0O0 : source (513,3208,0,0) = some P513L3208S0O0.box := by decide +kernel
theorem sourceP513L3217S1O0 : source (513,3217,1,0) = some P513L3217S1O0.box := by decide +kernel
theorem sourceP513L3245S0O0 : source (513,3245,0,0) = some P513L3245S0O0.box := by decide +kernel
theorem sourceP513L3251S0O0 : source (513,3251,0,0) = some P513L3251S0O0.box := by decide +kernel
theorem sourceP513L3287S0O0 : source (513,3287,0,0) = some P513L3287S0O0.box := by decide +kernel
theorem sourceP513L3288S0O0 : source (513,3288,0,0) = some P513L3288S0O0.box := by decide +kernel
theorem sourceP513L3291S0O0 : source (513,3291,0,0) = some P513L3291S0O0.box := by decide +kernel
theorem sourceP513L3358S1O0 : source (513,3358,1,0) = some P513L3358S1O0.box := by decide +kernel
theorem sourceP513L3360S1O0 : source (513,3360,1,0) = some P513L3360S1O0.box := by decide +kernel
theorem sourceP513L3365S2O0 : source (513,3365,2,0) = some P513L3365S2O0.box := by decide +kernel
theorem sourceP513L3371S2O0 : source (513,3371,2,0) = some P513L3371S2O0.box := by decide +kernel
theorem sourceP513L3373S0O0 : source (513,3373,0,0) = some P513L3373S0O0.box := by decide +kernel
theorem sourceP513L3373S2O0 : source (513,3373,2,0) = some P513L3373S2O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (513,3064,0,0) ∨ k = (513,3112,0,0) ∨ k = (513,3118,0,0) ∨ k = (513,3208,0,0) ∨ k = (513,3217,1,0) ∨ k = (513,3245,0,0) ∨ k = (513,3251,0,0) ∨ k = (513,3287,0,0) ∨ k = (513,3288,0,0) ∨ k = (513,3291,0,0) ∨ k = (513,3358,1,0) ∨ k = (513,3360,1,0) ∨ k = (513,3365,2,0) ∨ k = (513,3371,2,0) ∨ k = (513,3373,0,0) ∨ k = (513,3373,2,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0513.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P513L3064S0O0.box = b := Option.some.inj (sourceP513L3064S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0004.rowP513L3064S0O0 p w inside
  · subst k
    have same : P513L3112S0O0.box = b := Option.some.inj (sourceP513L3112S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0004.rowP513L3112S0O0 p w inside
  · subst k
    have same : P513L3118S0O0.box = b := Option.some.inj (sourceP513L3118S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0004.rowP513L3118S0O0 p w inside
  · subst k
    have same : P513L3208S0O0.box = b := Option.some.inj (sourceP513L3208S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0004.rowP513L3208S0O0 p w inside
  · subst k
    have same : P513L3217S1O0.box = b := Option.some.inj (sourceP513L3217S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0004.rowP513L3217S1O0 p w inside
  · subst k
    have same : P513L3245S0O0.box = b := Option.some.inj (sourceP513L3245S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0004.rowP513L3245S0O0 p w inside
  · subst k
    have same : P513L3251S0O0.box = b := Option.some.inj (sourceP513L3251S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0004.rowP513L3251S0O0 p w inside
  · subst k
    have same : P513L3287S0O0.box = b := Option.some.inj (sourceP513L3287S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0004.rowP513L3287S0O0 p w inside
  · subst k
    have same : P513L3288S0O0.box = b := Option.some.inj (sourceP513L3288S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0004.rowP513L3288S0O0 p w inside
  · subst k
    have same : P513L3291S0O0.box = b := Option.some.inj (sourceP513L3291S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0004.rowP513L3291S0O0 p w inside
  · subst k
    have same : P513L3358S1O0.box = b := Option.some.inj (sourceP513L3358S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0004.rowP513L3358S1O0 p w inside
  · subst k
    have same : P513L3360S1O0.box = b := Option.some.inj (sourceP513L3360S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0004.rowP513L3360S1O0 p w inside
  · subst k
    have same : P513L3365S2O0.box = b := Option.some.inj (sourceP513L3365S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0004.rowP513L3365S2O0 p w inside
  · subst k
    have same : P513L3371S2O0.box = b := Option.some.inj (sourceP513L3371S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0004.rowP513L3371S2O0 p w inside
  · subst k
    have same : P513L3373S0O0.box = b := Option.some.inj (sourceP513L3373S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0004.rowP513L3373S0O0 p w inside
  · subst k
    have same : P513L3373S2O0.box = b := Option.some.inj (sourceP513L3373S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0004.rowP513L3373S2O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0513Block0004
