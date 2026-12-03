import Cloud.Route.Crop.AppliedLinksPart0113Block0033
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0113Block0033
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((113,3731,7,0),P113L3731S7O0.box),((113,3744,0,0),P113L3744S0O0.box),((113,3744,1,0),P113L3744S1O0.box),((113,3744,2,0),P113L3744S2O0.box),((113,3747,3,0),P113L3747S3O0.box),((113,3747,4,0),P113L3747S4O0.box),((113,3747,5,0),P113L3747S5O0.box),((113,3747,6,0),P113L3747S6O0.box),((113,3747,8,0),P113L3747S8O0.box),((113,3747,9,0),P113L3747S9O0.box),((113,3748,2,0),P113L3748S2O0.box),((113,3757,4,0),P113L3757S4O0.box),((113,3757,5,0),P113L3757S5O0.box),((113,3757,6,0),P113L3757S6O0.box),((113,3757,10,0),P113L3757S10O0.box),((113,3757,11,0),P113L3757S11O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP113L3731S7O0 : source (113,3731,7,0) = some P113L3731S7O0.box := by decide +kernel
theorem sourceP113L3744S0O0 : source (113,3744,0,0) = some P113L3744S0O0.box := by decide +kernel
theorem sourceP113L3744S1O0 : source (113,3744,1,0) = some P113L3744S1O0.box := by decide +kernel
theorem sourceP113L3744S2O0 : source (113,3744,2,0) = some P113L3744S2O0.box := by decide +kernel
theorem sourceP113L3747S3O0 : source (113,3747,3,0) = some P113L3747S3O0.box := by decide +kernel
theorem sourceP113L3747S4O0 : source (113,3747,4,0) = some P113L3747S4O0.box := by decide +kernel
theorem sourceP113L3747S5O0 : source (113,3747,5,0) = some P113L3747S5O0.box := by decide +kernel
theorem sourceP113L3747S6O0 : source (113,3747,6,0) = some P113L3747S6O0.box := by decide +kernel
theorem sourceP113L3747S8O0 : source (113,3747,8,0) = some P113L3747S8O0.box := by decide +kernel
theorem sourceP113L3747S9O0 : source (113,3747,9,0) = some P113L3747S9O0.box := by decide +kernel
theorem sourceP113L3748S2O0 : source (113,3748,2,0) = some P113L3748S2O0.box := by decide +kernel
theorem sourceP113L3757S4O0 : source (113,3757,4,0) = some P113L3757S4O0.box := by decide +kernel
theorem sourceP113L3757S5O0 : source (113,3757,5,0) = some P113L3757S5O0.box := by decide +kernel
theorem sourceP113L3757S6O0 : source (113,3757,6,0) = some P113L3757S6O0.box := by decide +kernel
theorem sourceP113L3757S10O0 : source (113,3757,10,0) = some P113L3757S10O0.box := by decide +kernel
theorem sourceP113L3757S11O0 : source (113,3757,11,0) = some P113L3757S11O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (113,3731,7,0) ∨ k = (113,3744,0,0) ∨ k = (113,3744,1,0) ∨ k = (113,3744,2,0) ∨ k = (113,3747,3,0) ∨ k = (113,3747,4,0) ∨ k = (113,3747,5,0) ∨ k = (113,3747,6,0) ∨ k = (113,3747,8,0) ∨ k = (113,3747,9,0) ∨ k = (113,3748,2,0) ∨ k = (113,3757,4,0) ∨ k = (113,3757,5,0) ∨ k = (113,3757,6,0) ∨ k = (113,3757,10,0) ∨ k = (113,3757,11,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0113.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P113L3731S7O0.box = b := Option.some.inj (sourceP113L3731S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0033.rowP113L3731S7O0 p w inside
  · subst k
    have same : P113L3744S0O0.box = b := Option.some.inj (sourceP113L3744S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0033.rowP113L3744S0O0 p w inside
  · subst k
    have same : P113L3744S1O0.box = b := Option.some.inj (sourceP113L3744S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0033.rowP113L3744S1O0 p w inside
  · subst k
    have same : P113L3744S2O0.box = b := Option.some.inj (sourceP113L3744S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0033.rowP113L3744S2O0 p w inside
  · subst k
    have same : P113L3747S3O0.box = b := Option.some.inj (sourceP113L3747S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0033.rowP113L3747S3O0 p w inside
  · subst k
    have same : P113L3747S4O0.box = b := Option.some.inj (sourceP113L3747S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0033.rowP113L3747S4O0 p w inside
  · subst k
    have same : P113L3747S5O0.box = b := Option.some.inj (sourceP113L3747S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0033.rowP113L3747S5O0 p w inside
  · subst k
    have same : P113L3747S6O0.box = b := Option.some.inj (sourceP113L3747S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0033.rowP113L3747S6O0 p w inside
  · subst k
    have same : P113L3747S8O0.box = b := Option.some.inj (sourceP113L3747S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0033.rowP113L3747S8O0 p w inside
  · subst k
    have same : P113L3747S9O0.box = b := Option.some.inj (sourceP113L3747S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0033.rowP113L3747S9O0 p w inside
  · subst k
    have same : P113L3748S2O0.box = b := Option.some.inj (sourceP113L3748S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0033.rowP113L3748S2O0 p w inside
  · subst k
    have same : P113L3757S4O0.box = b := Option.some.inj (sourceP113L3757S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0033.rowP113L3757S4O0 p w inside
  · subst k
    have same : P113L3757S5O0.box = b := Option.some.inj (sourceP113L3757S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0033.rowP113L3757S5O0 p w inside
  · subst k
    have same : P113L3757S6O0.box = b := Option.some.inj (sourceP113L3757S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0033.rowP113L3757S6O0 p w inside
  · subst k
    have same : P113L3757S10O0.box = b := Option.some.inj (sourceP113L3757S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0033.rowP113L3757S10O0 p w inside
  · subst k
    have same : P113L3757S11O0.box = b := Option.some.inj (sourceP113L3757S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0033.rowP113L3757S11O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0113Block0033
