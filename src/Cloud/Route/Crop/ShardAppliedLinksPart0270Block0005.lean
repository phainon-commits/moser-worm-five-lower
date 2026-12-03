import Cloud.Route.Crop.AppliedLinksPart0270Block0005
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0270Block0005
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((270,4767,0,0),P270L4767S0O0.box),((270,4767,1,0),P270L4767S1O0.box),((270,4789,0,0),P270L4789S0O0.box),((270,4795,1,0),P270L4795S1O0.box),((270,5578,2,0),P270L5578S2O0.box),((270,5814,0,0),P270L5814S0O0.box),((270,5814,2,0),P270L5814S2O0.box),((270,5814,5,0),P270L5814S5O0.box),((270,5814,6,0),P270L5814S6O0.box),((270,5838,0,0),P270L5838S0O0.box),((270,5937,0,0),P270L5937S0O0.box),((270,5937,1,0),P270L5937S1O0.box),((270,5937,2,0),P270L5937S2O0.box),((270,5937,3,0),P270L5937S3O0.box),((270,5937,4,0),P270L5937S4O0.box),((270,6061,0,0),P270L6061S0O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP270L4767S0O0 : source (270,4767,0,0) = some P270L4767S0O0.box := by decide +kernel
theorem sourceP270L4767S1O0 : source (270,4767,1,0) = some P270L4767S1O0.box := by decide +kernel
theorem sourceP270L4789S0O0 : source (270,4789,0,0) = some P270L4789S0O0.box := by decide +kernel
theorem sourceP270L4795S1O0 : source (270,4795,1,0) = some P270L4795S1O0.box := by decide +kernel
theorem sourceP270L5578S2O0 : source (270,5578,2,0) = some P270L5578S2O0.box := by decide +kernel
theorem sourceP270L5814S0O0 : source (270,5814,0,0) = some P270L5814S0O0.box := by decide +kernel
theorem sourceP270L5814S2O0 : source (270,5814,2,0) = some P270L5814S2O0.box := by decide +kernel
theorem sourceP270L5814S5O0 : source (270,5814,5,0) = some P270L5814S5O0.box := by decide +kernel
theorem sourceP270L5814S6O0 : source (270,5814,6,0) = some P270L5814S6O0.box := by decide +kernel
theorem sourceP270L5838S0O0 : source (270,5838,0,0) = some P270L5838S0O0.box := by decide +kernel
theorem sourceP270L5937S0O0 : source (270,5937,0,0) = some P270L5937S0O0.box := by decide +kernel
theorem sourceP270L5937S1O0 : source (270,5937,1,0) = some P270L5937S1O0.box := by decide +kernel
theorem sourceP270L5937S2O0 : source (270,5937,2,0) = some P270L5937S2O0.box := by decide +kernel
theorem sourceP270L5937S3O0 : source (270,5937,3,0) = some P270L5937S3O0.box := by decide +kernel
theorem sourceP270L5937S4O0 : source (270,5937,4,0) = some P270L5937S4O0.box := by decide +kernel
theorem sourceP270L6061S0O0 : source (270,6061,0,0) = some P270L6061S0O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (270,4767,0,0) ∨ k = (270,4767,1,0) ∨ k = (270,4789,0,0) ∨ k = (270,4795,1,0) ∨ k = (270,5578,2,0) ∨ k = (270,5814,0,0) ∨ k = (270,5814,2,0) ∨ k = (270,5814,5,0) ∨ k = (270,5814,6,0) ∨ k = (270,5838,0,0) ∨ k = (270,5937,0,0) ∨ k = (270,5937,1,0) ∨ k = (270,5937,2,0) ∨ k = (270,5937,3,0) ∨ k = (270,5937,4,0) ∨ k = (270,6061,0,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0270.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P270L4767S0O0.box = b := Option.some.inj (sourceP270L4767S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0005.rowP270L4767S0O0 p w inside
  · subst k
    have same : P270L4767S1O0.box = b := Option.some.inj (sourceP270L4767S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0005.rowP270L4767S1O0 p w inside
  · subst k
    have same : P270L4789S0O0.box = b := Option.some.inj (sourceP270L4789S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0005.rowP270L4789S0O0 p w inside
  · subst k
    have same : P270L4795S1O0.box = b := Option.some.inj (sourceP270L4795S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0005.rowP270L4795S1O0 p w inside
  · subst k
    have same : P270L5578S2O0.box = b := Option.some.inj (sourceP270L5578S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0005.rowP270L5578S2O0 p w inside
  · subst k
    have same : P270L5814S0O0.box = b := Option.some.inj (sourceP270L5814S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0005.rowP270L5814S0O0 p w inside
  · subst k
    have same : P270L5814S2O0.box = b := Option.some.inj (sourceP270L5814S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0005.rowP270L5814S2O0 p w inside
  · subst k
    have same : P270L5814S5O0.box = b := Option.some.inj (sourceP270L5814S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0005.rowP270L5814S5O0 p w inside
  · subst k
    have same : P270L5814S6O0.box = b := Option.some.inj (sourceP270L5814S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0005.rowP270L5814S6O0 p w inside
  · subst k
    have same : P270L5838S0O0.box = b := Option.some.inj (sourceP270L5838S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0005.rowP270L5838S0O0 p w inside
  · subst k
    have same : P270L5937S0O0.box = b := Option.some.inj (sourceP270L5937S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0005.rowP270L5937S0O0 p w inside
  · subst k
    have same : P270L5937S1O0.box = b := Option.some.inj (sourceP270L5937S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0005.rowP270L5937S1O0 p w inside
  · subst k
    have same : P270L5937S2O0.box = b := Option.some.inj (sourceP270L5937S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0005.rowP270L5937S2O0 p w inside
  · subst k
    have same : P270L5937S3O0.box = b := Option.some.inj (sourceP270L5937S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0005.rowP270L5937S3O0 p w inside
  · subst k
    have same : P270L5937S4O0.box = b := Option.some.inj (sourceP270L5937S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0005.rowP270L5937S4O0 p w inside
  · subst k
    have same : P270L6061S0O0.box = b := Option.some.inj (sourceP270L6061S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0005.rowP270L6061S0O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0270Block0005
