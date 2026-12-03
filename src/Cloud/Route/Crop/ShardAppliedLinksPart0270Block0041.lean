import Cloud.Route.Crop.AppliedLinksPart0270Block0041
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0270Block0041
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((270,9352,1,0),P270L9352S1O0.box),((270,9358,2,0),P270L9358S2O0.box),((270,9358,5,0),P270L9358S5O0.box),((270,9358,6,0),P270L9358S6O0.box),((270,9358,7,0),P270L9358S7O0.box),((270,9364,2,0),P270L9364S2O0.box),((270,9364,6,0),P270L9364S6O0.box),((270,9370,2,0),P270L9370S2O0.box),((270,9370,4,0),P270L9370S4O0.box),((270,9370,6,0),P270L9370S6O0.box),((270,9377,0,0),P270L9377S0O0.box),((270,9377,1,0),P270L9377S1O0.box),((270,9377,3,0),P270L9377S3O0.box),((270,9377,5,0),P270L9377S5O0.box),((270,9378,0,0),P270L9378S0O0.box),((270,9378,1,0),P270L9378S1O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP270L9352S1O0 : source (270,9352,1,0) = some P270L9352S1O0.box := by decide +kernel
theorem sourceP270L9358S2O0 : source (270,9358,2,0) = some P270L9358S2O0.box := by decide +kernel
theorem sourceP270L9358S5O0 : source (270,9358,5,0) = some P270L9358S5O0.box := by decide +kernel
theorem sourceP270L9358S6O0 : source (270,9358,6,0) = some P270L9358S6O0.box := by decide +kernel
theorem sourceP270L9358S7O0 : source (270,9358,7,0) = some P270L9358S7O0.box := by decide +kernel
theorem sourceP270L9364S2O0 : source (270,9364,2,0) = some P270L9364S2O0.box := by decide +kernel
theorem sourceP270L9364S6O0 : source (270,9364,6,0) = some P270L9364S6O0.box := by decide +kernel
theorem sourceP270L9370S2O0 : source (270,9370,2,0) = some P270L9370S2O0.box := by decide +kernel
theorem sourceP270L9370S4O0 : source (270,9370,4,0) = some P270L9370S4O0.box := by decide +kernel
theorem sourceP270L9370S6O0 : source (270,9370,6,0) = some P270L9370S6O0.box := by decide +kernel
theorem sourceP270L9377S0O0 : source (270,9377,0,0) = some P270L9377S0O0.box := by decide +kernel
theorem sourceP270L9377S1O0 : source (270,9377,1,0) = some P270L9377S1O0.box := by decide +kernel
theorem sourceP270L9377S3O0 : source (270,9377,3,0) = some P270L9377S3O0.box := by decide +kernel
theorem sourceP270L9377S5O0 : source (270,9377,5,0) = some P270L9377S5O0.box := by decide +kernel
theorem sourceP270L9378S0O0 : source (270,9378,0,0) = some P270L9378S0O0.box := by decide +kernel
theorem sourceP270L9378S1O0 : source (270,9378,1,0) = some P270L9378S1O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (270,9352,1,0) ∨ k = (270,9358,2,0) ∨ k = (270,9358,5,0) ∨ k = (270,9358,6,0) ∨ k = (270,9358,7,0) ∨ k = (270,9364,2,0) ∨ k = (270,9364,6,0) ∨ k = (270,9370,2,0) ∨ k = (270,9370,4,0) ∨ k = (270,9370,6,0) ∨ k = (270,9377,0,0) ∨ k = (270,9377,1,0) ∨ k = (270,9377,3,0) ∨ k = (270,9377,5,0) ∨ k = (270,9378,0,0) ∨ k = (270,9378,1,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0270.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P270L9352S1O0.box = b := Option.some.inj (sourceP270L9352S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0041.rowP270L9352S1O0 p w inside
  · subst k
    have same : P270L9358S2O0.box = b := Option.some.inj (sourceP270L9358S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0041.rowP270L9358S2O0 p w inside
  · subst k
    have same : P270L9358S5O0.box = b := Option.some.inj (sourceP270L9358S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0041.rowP270L9358S5O0 p w inside
  · subst k
    have same : P270L9358S6O0.box = b := Option.some.inj (sourceP270L9358S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0041.rowP270L9358S6O0 p w inside
  · subst k
    have same : P270L9358S7O0.box = b := Option.some.inj (sourceP270L9358S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0041.rowP270L9358S7O0 p w inside
  · subst k
    have same : P270L9364S2O0.box = b := Option.some.inj (sourceP270L9364S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0041.rowP270L9364S2O0 p w inside
  · subst k
    have same : P270L9364S6O0.box = b := Option.some.inj (sourceP270L9364S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0041.rowP270L9364S6O0 p w inside
  · subst k
    have same : P270L9370S2O0.box = b := Option.some.inj (sourceP270L9370S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0041.rowP270L9370S2O0 p w inside
  · subst k
    have same : P270L9370S4O0.box = b := Option.some.inj (sourceP270L9370S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0041.rowP270L9370S4O0 p w inside
  · subst k
    have same : P270L9370S6O0.box = b := Option.some.inj (sourceP270L9370S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0041.rowP270L9370S6O0 p w inside
  · subst k
    have same : P270L9377S0O0.box = b := Option.some.inj (sourceP270L9377S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0041.rowP270L9377S0O0 p w inside
  · subst k
    have same : P270L9377S1O0.box = b := Option.some.inj (sourceP270L9377S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0041.rowP270L9377S1O0 p w inside
  · subst k
    have same : P270L9377S3O0.box = b := Option.some.inj (sourceP270L9377S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0041.rowP270L9377S3O0 p w inside
  · subst k
    have same : P270L9377S5O0.box = b := Option.some.inj (sourceP270L9377S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0041.rowP270L9377S5O0 p w inside
  · subst k
    have same : P270L9378S0O0.box = b := Option.some.inj (sourceP270L9378S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0041.rowP270L9378S0O0 p w inside
  · subst k
    have same : P270L9378S1O0.box = b := Option.some.inj (sourceP270L9378S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0041.rowP270L9378S1O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0270Block0041
