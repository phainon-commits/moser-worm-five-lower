import Cloud.Route.Crop.AppliedLinksPart0783Block0034
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0783Block0034
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((783,3883,5,0),P783L3883S5O0.box),((783,3883,6,0),P783L3883S6O0.box),((783,3883,7,0),P783L3883S7O0.box),((783,3883,8,0),P783L3883S8O0.box),((783,3883,9,0),P783L3883S9O0.box),((783,3883,10,0),P783L3883S10O0.box),((783,3961,0,0),P783L3961S0O0.box),((783,3961,1,0),P783L3961S1O0.box),((783,3961,4,0),P783L3961S4O0.box),((783,3961,6,0),P783L3961S6O0.box),((783,3961,8,0),P783L3961S8O0.box),((783,3962,0,0),P783L3962S0O0.box),((783,3962,1,0),P783L3962S1O0.box),((783,3962,2,0),P783L3962S2O0.box),((783,3962,3,0),P783L3962S3O0.box),((783,3962,4,0),P783L3962S4O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP783L3883S5O0 : source (783,3883,5,0) = some P783L3883S5O0.box := by decide +kernel
theorem sourceP783L3883S6O0 : source (783,3883,6,0) = some P783L3883S6O0.box := by decide +kernel
theorem sourceP783L3883S7O0 : source (783,3883,7,0) = some P783L3883S7O0.box := by decide +kernel
theorem sourceP783L3883S8O0 : source (783,3883,8,0) = some P783L3883S8O0.box := by decide +kernel
theorem sourceP783L3883S9O0 : source (783,3883,9,0) = some P783L3883S9O0.box := by decide +kernel
theorem sourceP783L3883S10O0 : source (783,3883,10,0) = some P783L3883S10O0.box := by decide +kernel
theorem sourceP783L3961S0O0 : source (783,3961,0,0) = some P783L3961S0O0.box := by decide +kernel
theorem sourceP783L3961S1O0 : source (783,3961,1,0) = some P783L3961S1O0.box := by decide +kernel
theorem sourceP783L3961S4O0 : source (783,3961,4,0) = some P783L3961S4O0.box := by decide +kernel
theorem sourceP783L3961S6O0 : source (783,3961,6,0) = some P783L3961S6O0.box := by decide +kernel
theorem sourceP783L3961S8O0 : source (783,3961,8,0) = some P783L3961S8O0.box := by decide +kernel
theorem sourceP783L3962S0O0 : source (783,3962,0,0) = some P783L3962S0O0.box := by decide +kernel
theorem sourceP783L3962S1O0 : source (783,3962,1,0) = some P783L3962S1O0.box := by decide +kernel
theorem sourceP783L3962S2O0 : source (783,3962,2,0) = some P783L3962S2O0.box := by decide +kernel
theorem sourceP783L3962S3O0 : source (783,3962,3,0) = some P783L3962S3O0.box := by decide +kernel
theorem sourceP783L3962S4O0 : source (783,3962,4,0) = some P783L3962S4O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (783,3883,5,0) ∨ k = (783,3883,6,0) ∨ k = (783,3883,7,0) ∨ k = (783,3883,8,0) ∨ k = (783,3883,9,0) ∨ k = (783,3883,10,0) ∨ k = (783,3961,0,0) ∨ k = (783,3961,1,0) ∨ k = (783,3961,4,0) ∨ k = (783,3961,6,0) ∨ k = (783,3961,8,0) ∨ k = (783,3962,0,0) ∨ k = (783,3962,1,0) ∨ k = (783,3962,2,0) ∨ k = (783,3962,3,0) ∨ k = (783,3962,4,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0783.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P783L3883S5O0.box = b := Option.some.inj (sourceP783L3883S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0034.rowP783L3883S5O0 p w inside
  · subst k
    have same : P783L3883S6O0.box = b := Option.some.inj (sourceP783L3883S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0034.rowP783L3883S6O0 p w inside
  · subst k
    have same : P783L3883S7O0.box = b := Option.some.inj (sourceP783L3883S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0034.rowP783L3883S7O0 p w inside
  · subst k
    have same : P783L3883S8O0.box = b := Option.some.inj (sourceP783L3883S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0034.rowP783L3883S8O0 p w inside
  · subst k
    have same : P783L3883S9O0.box = b := Option.some.inj (sourceP783L3883S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0034.rowP783L3883S9O0 p w inside
  · subst k
    have same : P783L3883S10O0.box = b := Option.some.inj (sourceP783L3883S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0034.rowP783L3883S10O0 p w inside
  · subst k
    have same : P783L3961S0O0.box = b := Option.some.inj (sourceP783L3961S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0034.rowP783L3961S0O0 p w inside
  · subst k
    have same : P783L3961S1O0.box = b := Option.some.inj (sourceP783L3961S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0034.rowP783L3961S1O0 p w inside
  · subst k
    have same : P783L3961S4O0.box = b := Option.some.inj (sourceP783L3961S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0034.rowP783L3961S4O0 p w inside
  · subst k
    have same : P783L3961S6O0.box = b := Option.some.inj (sourceP783L3961S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0034.rowP783L3961S6O0 p w inside
  · subst k
    have same : P783L3961S8O0.box = b := Option.some.inj (sourceP783L3961S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0034.rowP783L3961S8O0 p w inside
  · subst k
    have same : P783L3962S0O0.box = b := Option.some.inj (sourceP783L3962S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0034.rowP783L3962S0O0 p w inside
  · subst k
    have same : P783L3962S1O0.box = b := Option.some.inj (sourceP783L3962S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0034.rowP783L3962S1O0 p w inside
  · subst k
    have same : P783L3962S2O0.box = b := Option.some.inj (sourceP783L3962S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0034.rowP783L3962S2O0 p w inside
  · subst k
    have same : P783L3962S3O0.box = b := Option.some.inj (sourceP783L3962S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0034.rowP783L3962S3O0 p w inside
  · subst k
    have same : P783L3962S4O0.box = b := Option.some.inj (sourceP783L3962S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0034.rowP783L3962S4O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0783Block0034
