import Cloud.Route.Crop.AppliedLinksPart0270Block0002
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0270Block0002
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((270,865,5,0),P270L865S5O0.box),((270,865,6,0),P270L865S6O0.box),((270,865,7,0),P270L865S7O0.box),((270,911,0,0),P270L911S0O0.box),((270,911,3,0),P270L911S3O0.box),((270,911,7,0),P270L911S7O0.box),((270,911,10,0),P270L911S10O0.box),((270,911,11,0),P270L911S11O0.box),((270,911,19,0),P270L911S19O0.box),((270,911,20,0),P270L911S20O0.box),((270,911,21,0),P270L911S21O0.box),((270,1198,2,0),P270L1198S2O0.box),((270,1198,3,0),P270L1198S3O0.box),((270,1198,5,0),P270L1198S5O0.box),((270,1441,0,0),P270L1441S0O0.box),((270,1441,1,0),P270L1441S1O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP270L865S5O0 : source (270,865,5,0) = some P270L865S5O0.box := by decide +kernel
theorem sourceP270L865S6O0 : source (270,865,6,0) = some P270L865S6O0.box := by decide +kernel
theorem sourceP270L865S7O0 : source (270,865,7,0) = some P270L865S7O0.box := by decide +kernel
theorem sourceP270L911S0O0 : source (270,911,0,0) = some P270L911S0O0.box := by decide +kernel
theorem sourceP270L911S3O0 : source (270,911,3,0) = some P270L911S3O0.box := by decide +kernel
theorem sourceP270L911S7O0 : source (270,911,7,0) = some P270L911S7O0.box := by decide +kernel
theorem sourceP270L911S10O0 : source (270,911,10,0) = some P270L911S10O0.box := by decide +kernel
theorem sourceP270L911S11O0 : source (270,911,11,0) = some P270L911S11O0.box := by decide +kernel
theorem sourceP270L911S19O0 : source (270,911,19,0) = some P270L911S19O0.box := by decide +kernel
theorem sourceP270L911S20O0 : source (270,911,20,0) = some P270L911S20O0.box := by decide +kernel
theorem sourceP270L911S21O0 : source (270,911,21,0) = some P270L911S21O0.box := by decide +kernel
theorem sourceP270L1198S2O0 : source (270,1198,2,0) = some P270L1198S2O0.box := by decide +kernel
theorem sourceP270L1198S3O0 : source (270,1198,3,0) = some P270L1198S3O0.box := by decide +kernel
theorem sourceP270L1198S5O0 : source (270,1198,5,0) = some P270L1198S5O0.box := by decide +kernel
theorem sourceP270L1441S0O0 : source (270,1441,0,0) = some P270L1441S0O0.box := by decide +kernel
theorem sourceP270L1441S1O0 : source (270,1441,1,0) = some P270L1441S1O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (270,865,5,0) ∨ k = (270,865,6,0) ∨ k = (270,865,7,0) ∨ k = (270,911,0,0) ∨ k = (270,911,3,0) ∨ k = (270,911,7,0) ∨ k = (270,911,10,0) ∨ k = (270,911,11,0) ∨ k = (270,911,19,0) ∨ k = (270,911,20,0) ∨ k = (270,911,21,0) ∨ k = (270,1198,2,0) ∨ k = (270,1198,3,0) ∨ k = (270,1198,5,0) ∨ k = (270,1441,0,0) ∨ k = (270,1441,1,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0270.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P270L865S5O0.box = b := Option.some.inj (sourceP270L865S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0002.rowP270L865S5O0 p w inside
  · subst k
    have same : P270L865S6O0.box = b := Option.some.inj (sourceP270L865S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0002.rowP270L865S6O0 p w inside
  · subst k
    have same : P270L865S7O0.box = b := Option.some.inj (sourceP270L865S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0002.rowP270L865S7O0 p w inside
  · subst k
    have same : P270L911S0O0.box = b := Option.some.inj (sourceP270L911S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0002.rowP270L911S0O0 p w inside
  · subst k
    have same : P270L911S3O0.box = b := Option.some.inj (sourceP270L911S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0002.rowP270L911S3O0 p w inside
  · subst k
    have same : P270L911S7O0.box = b := Option.some.inj (sourceP270L911S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0002.rowP270L911S7O0 p w inside
  · subst k
    have same : P270L911S10O0.box = b := Option.some.inj (sourceP270L911S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0002.rowP270L911S10O0 p w inside
  · subst k
    have same : P270L911S11O0.box = b := Option.some.inj (sourceP270L911S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0002.rowP270L911S11O0 p w inside
  · subst k
    have same : P270L911S19O0.box = b := Option.some.inj (sourceP270L911S19O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0002.rowP270L911S19O0 p w inside
  · subst k
    have same : P270L911S20O0.box = b := Option.some.inj (sourceP270L911S20O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0002.rowP270L911S20O0 p w inside
  · subst k
    have same : P270L911S21O0.box = b := Option.some.inj (sourceP270L911S21O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0002.rowP270L911S21O0 p w inside
  · subst k
    have same : P270L1198S2O0.box = b := Option.some.inj (sourceP270L1198S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0002.rowP270L1198S2O0 p w inside
  · subst k
    have same : P270L1198S3O0.box = b := Option.some.inj (sourceP270L1198S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0002.rowP270L1198S3O0 p w inside
  · subst k
    have same : P270L1198S5O0.box = b := Option.some.inj (sourceP270L1198S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0002.rowP270L1198S5O0 p w inside
  · subst k
    have same : P270L1441S0O0.box = b := Option.some.inj (sourceP270L1441S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0002.rowP270L1441S0O0 p w inside
  · subst k
    have same : P270L1441S1O0.box = b := Option.some.inj (sourceP270L1441S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0002.rowP270L1441S1O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0270Block0002
