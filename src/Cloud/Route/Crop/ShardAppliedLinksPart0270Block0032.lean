import Cloud.Route.Crop.AppliedLinksPart0270Block0032
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0270Block0032
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((270,8509,0,0),P270L8509S0O0.box),((270,8509,1,0),P270L8509S1O0.box),((270,8509,5,0),P270L8509S5O0.box),((270,8509,6,0),P270L8509S6O0.box),((270,8509,11,0),P270L8509S11O0.box),((270,8509,12,0),P270L8509S12O0.box),((270,8519,0,0),P270L8519S0O0.box),((270,8522,2,0),P270L8522S2O0.box),((270,8525,0,0),P270L8525S0O0.box),((270,8530,0,0),P270L8530S0O0.box),((270,8530,1,0),P270L8530S1O0.box),((270,8530,2,0),P270L8530S2O0.box),((270,8533,0,0),P270L8533S0O0.box),((270,8533,1,0),P270L8533S1O0.box),((270,8533,2,0),P270L8533S2O0.box),((270,8533,3,0),P270L8533S3O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP270L8509S0O0 : source (270,8509,0,0) = some P270L8509S0O0.box := by decide +kernel
theorem sourceP270L8509S1O0 : source (270,8509,1,0) = some P270L8509S1O0.box := by decide +kernel
theorem sourceP270L8509S5O0 : source (270,8509,5,0) = some P270L8509S5O0.box := by decide +kernel
theorem sourceP270L8509S6O0 : source (270,8509,6,0) = some P270L8509S6O0.box := by decide +kernel
theorem sourceP270L8509S11O0 : source (270,8509,11,0) = some P270L8509S11O0.box := by decide +kernel
theorem sourceP270L8509S12O0 : source (270,8509,12,0) = some P270L8509S12O0.box := by decide +kernel
theorem sourceP270L8519S0O0 : source (270,8519,0,0) = some P270L8519S0O0.box := by decide +kernel
theorem sourceP270L8522S2O0 : source (270,8522,2,0) = some P270L8522S2O0.box := by decide +kernel
theorem sourceP270L8525S0O0 : source (270,8525,0,0) = some P270L8525S0O0.box := by decide +kernel
theorem sourceP270L8530S0O0 : source (270,8530,0,0) = some P270L8530S0O0.box := by decide +kernel
theorem sourceP270L8530S1O0 : source (270,8530,1,0) = some P270L8530S1O0.box := by decide +kernel
theorem sourceP270L8530S2O0 : source (270,8530,2,0) = some P270L8530S2O0.box := by decide +kernel
theorem sourceP270L8533S0O0 : source (270,8533,0,0) = some P270L8533S0O0.box := by decide +kernel
theorem sourceP270L8533S1O0 : source (270,8533,1,0) = some P270L8533S1O0.box := by decide +kernel
theorem sourceP270L8533S2O0 : source (270,8533,2,0) = some P270L8533S2O0.box := by decide +kernel
theorem sourceP270L8533S3O0 : source (270,8533,3,0) = some P270L8533S3O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (270,8509,0,0) ∨ k = (270,8509,1,0) ∨ k = (270,8509,5,0) ∨ k = (270,8509,6,0) ∨ k = (270,8509,11,0) ∨ k = (270,8509,12,0) ∨ k = (270,8519,0,0) ∨ k = (270,8522,2,0) ∨ k = (270,8525,0,0) ∨ k = (270,8530,0,0) ∨ k = (270,8530,1,0) ∨ k = (270,8530,2,0) ∨ k = (270,8533,0,0) ∨ k = (270,8533,1,0) ∨ k = (270,8533,2,0) ∨ k = (270,8533,3,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0270.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P270L8509S0O0.box = b := Option.some.inj (sourceP270L8509S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0032.rowP270L8509S0O0 p w inside
  · subst k
    have same : P270L8509S1O0.box = b := Option.some.inj (sourceP270L8509S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0032.rowP270L8509S1O0 p w inside
  · subst k
    have same : P270L8509S5O0.box = b := Option.some.inj (sourceP270L8509S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0032.rowP270L8509S5O0 p w inside
  · subst k
    have same : P270L8509S6O0.box = b := Option.some.inj (sourceP270L8509S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0032.rowP270L8509S6O0 p w inside
  · subst k
    have same : P270L8509S11O0.box = b := Option.some.inj (sourceP270L8509S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0032.rowP270L8509S11O0 p w inside
  · subst k
    have same : P270L8509S12O0.box = b := Option.some.inj (sourceP270L8509S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0032.rowP270L8509S12O0 p w inside
  · subst k
    have same : P270L8519S0O0.box = b := Option.some.inj (sourceP270L8519S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0032.rowP270L8519S0O0 p w inside
  · subst k
    have same : P270L8522S2O0.box = b := Option.some.inj (sourceP270L8522S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0032.rowP270L8522S2O0 p w inside
  · subst k
    have same : P270L8525S0O0.box = b := Option.some.inj (sourceP270L8525S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0032.rowP270L8525S0O0 p w inside
  · subst k
    have same : P270L8530S0O0.box = b := Option.some.inj (sourceP270L8530S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0032.rowP270L8530S0O0 p w inside
  · subst k
    have same : P270L8530S1O0.box = b := Option.some.inj (sourceP270L8530S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0032.rowP270L8530S1O0 p w inside
  · subst k
    have same : P270L8530S2O0.box = b := Option.some.inj (sourceP270L8530S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0032.rowP270L8530S2O0 p w inside
  · subst k
    have same : P270L8533S0O0.box = b := Option.some.inj (sourceP270L8533S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0032.rowP270L8533S0O0 p w inside
  · subst k
    have same : P270L8533S1O0.box = b := Option.some.inj (sourceP270L8533S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0032.rowP270L8533S1O0 p w inside
  · subst k
    have same : P270L8533S2O0.box = b := Option.some.inj (sourceP270L8533S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0032.rowP270L8533S2O0 p w inside
  · subst k
    have same : P270L8533S3O0.box = b := Option.some.inj (sourceP270L8533S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0032.rowP270L8533S3O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0270Block0032
