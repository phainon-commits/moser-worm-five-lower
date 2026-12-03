import Cloud.Route.Crop.AppliedLinksPart0643Block0005
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0643Block0005
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((643,3697,0,0),P643L3697S0O0.box),((643,3697,1,0),P643L3697S1O0.box),((643,3697,4,0),P643L3697S4O0.box),((643,3697,5,0),P643L3697S5O0.box),((643,3697,7,0),P643L3697S7O0.box),((643,3697,8,0),P643L3697S8O0.box),((643,3747,0,0),P643L3747S0O0.box),((643,3747,1,0),P643L3747S1O0.box),((643,3747,2,0),P643L3747S2O0.box),((643,3747,3,0),P643L3747S3O0.box),((643,3747,4,0),P643L3747S4O0.box),((643,3747,5,0),P643L3747S5O0.box),((643,3747,6,0),P643L3747S6O0.box),((643,3747,7,0),P643L3747S7O0.box),((643,3748,0,0),P643L3748S0O0.box),((643,3748,3,0),P643L3748S3O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP643L3697S0O0 : source (643,3697,0,0) = some P643L3697S0O0.box := by decide +kernel
theorem sourceP643L3697S1O0 : source (643,3697,1,0) = some P643L3697S1O0.box := by decide +kernel
theorem sourceP643L3697S4O0 : source (643,3697,4,0) = some P643L3697S4O0.box := by decide +kernel
theorem sourceP643L3697S5O0 : source (643,3697,5,0) = some P643L3697S5O0.box := by decide +kernel
theorem sourceP643L3697S7O0 : source (643,3697,7,0) = some P643L3697S7O0.box := by decide +kernel
theorem sourceP643L3697S8O0 : source (643,3697,8,0) = some P643L3697S8O0.box := by decide +kernel
theorem sourceP643L3747S0O0 : source (643,3747,0,0) = some P643L3747S0O0.box := by decide +kernel
theorem sourceP643L3747S1O0 : source (643,3747,1,0) = some P643L3747S1O0.box := by decide +kernel
theorem sourceP643L3747S2O0 : source (643,3747,2,0) = some P643L3747S2O0.box := by decide +kernel
theorem sourceP643L3747S3O0 : source (643,3747,3,0) = some P643L3747S3O0.box := by decide +kernel
theorem sourceP643L3747S4O0 : source (643,3747,4,0) = some P643L3747S4O0.box := by decide +kernel
theorem sourceP643L3747S5O0 : source (643,3747,5,0) = some P643L3747S5O0.box := by decide +kernel
theorem sourceP643L3747S6O0 : source (643,3747,6,0) = some P643L3747S6O0.box := by decide +kernel
theorem sourceP643L3747S7O0 : source (643,3747,7,0) = some P643L3747S7O0.box := by decide +kernel
theorem sourceP643L3748S0O0 : source (643,3748,0,0) = some P643L3748S0O0.box := by decide +kernel
theorem sourceP643L3748S3O0 : source (643,3748,3,0) = some P643L3748S3O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (643,3697,0,0) ∨ k = (643,3697,1,0) ∨ k = (643,3697,4,0) ∨ k = (643,3697,5,0) ∨ k = (643,3697,7,0) ∨ k = (643,3697,8,0) ∨ k = (643,3747,0,0) ∨ k = (643,3747,1,0) ∨ k = (643,3747,2,0) ∨ k = (643,3747,3,0) ∨ k = (643,3747,4,0) ∨ k = (643,3747,5,0) ∨ k = (643,3747,6,0) ∨ k = (643,3747,7,0) ∨ k = (643,3748,0,0) ∨ k = (643,3748,3,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0643.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P643L3697S0O0.box = b := Option.some.inj (sourceP643L3697S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0005.rowP643L3697S0O0 p w inside
  · subst k
    have same : P643L3697S1O0.box = b := Option.some.inj (sourceP643L3697S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0005.rowP643L3697S1O0 p w inside
  · subst k
    have same : P643L3697S4O0.box = b := Option.some.inj (sourceP643L3697S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0005.rowP643L3697S4O0 p w inside
  · subst k
    have same : P643L3697S5O0.box = b := Option.some.inj (sourceP643L3697S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0005.rowP643L3697S5O0 p w inside
  · subst k
    have same : P643L3697S7O0.box = b := Option.some.inj (sourceP643L3697S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0005.rowP643L3697S7O0 p w inside
  · subst k
    have same : P643L3697S8O0.box = b := Option.some.inj (sourceP643L3697S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0005.rowP643L3697S8O0 p w inside
  · subst k
    have same : P643L3747S0O0.box = b := Option.some.inj (sourceP643L3747S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0005.rowP643L3747S0O0 p w inside
  · subst k
    have same : P643L3747S1O0.box = b := Option.some.inj (sourceP643L3747S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0005.rowP643L3747S1O0 p w inside
  · subst k
    have same : P643L3747S2O0.box = b := Option.some.inj (sourceP643L3747S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0005.rowP643L3747S2O0 p w inside
  · subst k
    have same : P643L3747S3O0.box = b := Option.some.inj (sourceP643L3747S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0005.rowP643L3747S3O0 p w inside
  · subst k
    have same : P643L3747S4O0.box = b := Option.some.inj (sourceP643L3747S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0005.rowP643L3747S4O0 p w inside
  · subst k
    have same : P643L3747S5O0.box = b := Option.some.inj (sourceP643L3747S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0005.rowP643L3747S5O0 p w inside
  · subst k
    have same : P643L3747S6O0.box = b := Option.some.inj (sourceP643L3747S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0005.rowP643L3747S6O0 p w inside
  · subst k
    have same : P643L3747S7O0.box = b := Option.some.inj (sourceP643L3747S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0005.rowP643L3747S7O0 p w inside
  · subst k
    have same : P643L3748S0O0.box = b := Option.some.inj (sourceP643L3748S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0005.rowP643L3748S0O0 p w inside
  · subst k
    have same : P643L3748S3O0.box = b := Option.some.inj (sourceP643L3748S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0005.rowP643L3748S3O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0643Block0005
