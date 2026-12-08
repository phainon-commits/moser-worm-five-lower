import Cloud.Route.Crop.AppliedLinksPart0270Block0010
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0270Block0010
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((270,7823,0,0),P270L7823S0O0.box),((270,7823,1,0),P270L7823S1O0.box),((270,7823,2,0),P270L7823S2O0.box),((270,7823,12,0),P270L7823S12O0.box),((270,7823,15,0),P270L7823S15O0.box),((270,7823,22,0),P270L7823S22O0.box),((270,7824,0,0),P270L7824S0O0.box),((270,7824,14,0),P270L7824S14O0.box),((270,7824,19,0),P270L7824S19O0.box),((270,7824,20,0),P270L7824S20O0.box),((270,7824,21,0),P270L7824S21O0.box),((270,7825,0,0),P270L7825S0O0.box),((270,7825,1,0),P270L7825S1O0.box),((270,7825,2,0),P270L7825S2O0.box),((270,7825,3,0),P270L7825S3O0.box),((270,7825,4,0),P270L7825S4O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP270L7823S0O0 : source (270,7823,0,0) = some P270L7823S0O0.box := by decide +kernel
theorem sourceP270L7823S1O0 : source (270,7823,1,0) = some P270L7823S1O0.box := by decide +kernel
theorem sourceP270L7823S2O0 : source (270,7823,2,0) = some P270L7823S2O0.box := by decide +kernel
theorem sourceP270L7823S12O0 : source (270,7823,12,0) = some P270L7823S12O0.box := by decide +kernel
theorem sourceP270L7823S15O0 : source (270,7823,15,0) = some P270L7823S15O0.box := by decide +kernel
theorem sourceP270L7823S22O0 : source (270,7823,22,0) = some P270L7823S22O0.box := by decide +kernel
theorem sourceP270L7824S0O0 : source (270,7824,0,0) = some P270L7824S0O0.box := by decide +kernel
theorem sourceP270L7824S14O0 : source (270,7824,14,0) = some P270L7824S14O0.box := by decide +kernel
theorem sourceP270L7824S19O0 : source (270,7824,19,0) = some P270L7824S19O0.box := by decide +kernel
theorem sourceP270L7824S20O0 : source (270,7824,20,0) = some P270L7824S20O0.box := by decide +kernel
theorem sourceP270L7824S21O0 : source (270,7824,21,0) = some P270L7824S21O0.box := by decide +kernel
theorem sourceP270L7825S0O0 : source (270,7825,0,0) = some P270L7825S0O0.box := by decide +kernel
theorem sourceP270L7825S1O0 : source (270,7825,1,0) = some P270L7825S1O0.box := by decide +kernel
theorem sourceP270L7825S2O0 : source (270,7825,2,0) = some P270L7825S2O0.box := by decide +kernel
theorem sourceP270L7825S3O0 : source (270,7825,3,0) = some P270L7825S3O0.box := by decide +kernel
theorem sourceP270L7825S4O0 : source (270,7825,4,0) = some P270L7825S4O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (270,7823,0,0) ∨ k = (270,7823,1,0) ∨ k = (270,7823,2,0) ∨ k = (270,7823,12,0) ∨ k = (270,7823,15,0) ∨ k = (270,7823,22,0) ∨ k = (270,7824,0,0) ∨ k = (270,7824,14,0) ∨ k = (270,7824,19,0) ∨ k = (270,7824,20,0) ∨ k = (270,7824,21,0) ∨ k = (270,7825,0,0) ∨ k = (270,7825,1,0) ∨ k = (270,7825,2,0) ∨ k = (270,7825,3,0) ∨ k = (270,7825,4,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0270.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P270L7823S0O0.box = b := Option.some.inj (sourceP270L7823S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0010.rowP270L7823S0O0 p w inside
  · subst k
    have same : P270L7823S1O0.box = b := Option.some.inj (sourceP270L7823S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0010.rowP270L7823S1O0 p w inside
  · subst k
    have same : P270L7823S2O0.box = b := Option.some.inj (sourceP270L7823S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0010.rowP270L7823S2O0 p w inside
  · subst k
    have same : P270L7823S12O0.box = b := Option.some.inj (sourceP270L7823S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0010.rowP270L7823S12O0 p w inside
  · subst k
    have same : P270L7823S15O0.box = b := Option.some.inj (sourceP270L7823S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0010.rowP270L7823S15O0 p w inside
  · subst k
    have same : P270L7823S22O0.box = b := Option.some.inj (sourceP270L7823S22O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0010.rowP270L7823S22O0 p w inside
  · subst k
    have same : P270L7824S0O0.box = b := Option.some.inj (sourceP270L7824S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0010.rowP270L7824S0O0 p w inside
  · subst k
    have same : P270L7824S14O0.box = b := Option.some.inj (sourceP270L7824S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0010.rowP270L7824S14O0 p w inside
  · subst k
    have same : P270L7824S19O0.box = b := Option.some.inj (sourceP270L7824S19O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0010.rowP270L7824S19O0 p w inside
  · subst k
    have same : P270L7824S20O0.box = b := Option.some.inj (sourceP270L7824S20O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0010.rowP270L7824S20O0 p w inside
  · subst k
    have same : P270L7824S21O0.box = b := Option.some.inj (sourceP270L7824S21O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0010.rowP270L7824S21O0 p w inside
  · subst k
    have same : P270L7825S0O0.box = b := Option.some.inj (sourceP270L7825S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0010.rowP270L7825S0O0 p w inside
  · subst k
    have same : P270L7825S1O0.box = b := Option.some.inj (sourceP270L7825S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0010.rowP270L7825S1O0 p w inside
  · subst k
    have same : P270L7825S2O0.box = b := Option.some.inj (sourceP270L7825S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0010.rowP270L7825S2O0 p w inside
  · subst k
    have same : P270L7825S3O0.box = b := Option.some.inj (sourceP270L7825S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0010.rowP270L7825S3O0 p w inside
  · subst k
    have same : P270L7825S4O0.box = b := Option.some.inj (sourceP270L7825S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0010.rowP270L7825S4O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0270Block0010
