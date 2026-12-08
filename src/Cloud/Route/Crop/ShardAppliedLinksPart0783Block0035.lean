import Cloud.Route.Crop.AppliedLinksPart0783Block0035
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0783Block0035
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((783,3962,5,0),P783L3962S5O0.box),((783,3962,7,0),P783L3962S7O0.box),((783,3962,8,0),P783L3962S8O0.box),((783,3962,9,0),P783L3962S9O0.box),((783,3978,0,0),P783L3978S0O0.box),((783,3978,3,0),P783L3978S3O0.box),((783,3978,5,0),P783L3978S5O0.box),((783,3978,7,0),P783L3978S7O0.box),((783,3979,0,0),P783L3979S0O0.box),((783,3979,1,0),P783L3979S1O0.box),((783,3979,2,0),P783L3979S2O0.box),((783,3979,3,0),P783L3979S3O0.box),((783,3979,4,0),P783L3979S4O0.box),((783,3979,5,0),P783L3979S5O0.box),((783,3979,6,0),P783L3979S6O0.box),((783,4007,0,0),P783L4007S0O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP783L3962S5O0 : source (783,3962,5,0) = some P783L3962S5O0.box := by decide +kernel
theorem sourceP783L3962S7O0 : source (783,3962,7,0) = some P783L3962S7O0.box := by decide +kernel
theorem sourceP783L3962S8O0 : source (783,3962,8,0) = some P783L3962S8O0.box := by decide +kernel
theorem sourceP783L3962S9O0 : source (783,3962,9,0) = some P783L3962S9O0.box := by decide +kernel
theorem sourceP783L3978S0O0 : source (783,3978,0,0) = some P783L3978S0O0.box := by decide +kernel
theorem sourceP783L3978S3O0 : source (783,3978,3,0) = some P783L3978S3O0.box := by decide +kernel
theorem sourceP783L3978S5O0 : source (783,3978,5,0) = some P783L3978S5O0.box := by decide +kernel
theorem sourceP783L3978S7O0 : source (783,3978,7,0) = some P783L3978S7O0.box := by decide +kernel
theorem sourceP783L3979S0O0 : source (783,3979,0,0) = some P783L3979S0O0.box := by decide +kernel
theorem sourceP783L3979S1O0 : source (783,3979,1,0) = some P783L3979S1O0.box := by decide +kernel
theorem sourceP783L3979S2O0 : source (783,3979,2,0) = some P783L3979S2O0.box := by decide +kernel
theorem sourceP783L3979S3O0 : source (783,3979,3,0) = some P783L3979S3O0.box := by decide +kernel
theorem sourceP783L3979S4O0 : source (783,3979,4,0) = some P783L3979S4O0.box := by decide +kernel
theorem sourceP783L3979S5O0 : source (783,3979,5,0) = some P783L3979S5O0.box := by decide +kernel
theorem sourceP783L3979S6O0 : source (783,3979,6,0) = some P783L3979S6O0.box := by decide +kernel
theorem sourceP783L4007S0O0 : source (783,4007,0,0) = some P783L4007S0O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (783,3962,5,0) ∨ k = (783,3962,7,0) ∨ k = (783,3962,8,0) ∨ k = (783,3962,9,0) ∨ k = (783,3978,0,0) ∨ k = (783,3978,3,0) ∨ k = (783,3978,5,0) ∨ k = (783,3978,7,0) ∨ k = (783,3979,0,0) ∨ k = (783,3979,1,0) ∨ k = (783,3979,2,0) ∨ k = (783,3979,3,0) ∨ k = (783,3979,4,0) ∨ k = (783,3979,5,0) ∨ k = (783,3979,6,0) ∨ k = (783,4007,0,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0783.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P783L3962S5O0.box = b := Option.some.inj (sourceP783L3962S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0035.rowP783L3962S5O0 p w inside
  · subst k
    have same : P783L3962S7O0.box = b := Option.some.inj (sourceP783L3962S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0035.rowP783L3962S7O0 p w inside
  · subst k
    have same : P783L3962S8O0.box = b := Option.some.inj (sourceP783L3962S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0035.rowP783L3962S8O0 p w inside
  · subst k
    have same : P783L3962S9O0.box = b := Option.some.inj (sourceP783L3962S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0035.rowP783L3962S9O0 p w inside
  · subst k
    have same : P783L3978S0O0.box = b := Option.some.inj (sourceP783L3978S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0035.rowP783L3978S0O0 p w inside
  · subst k
    have same : P783L3978S3O0.box = b := Option.some.inj (sourceP783L3978S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0035.rowP783L3978S3O0 p w inside
  · subst k
    have same : P783L3978S5O0.box = b := Option.some.inj (sourceP783L3978S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0035.rowP783L3978S5O0 p w inside
  · subst k
    have same : P783L3978S7O0.box = b := Option.some.inj (sourceP783L3978S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0035.rowP783L3978S7O0 p w inside
  · subst k
    have same : P783L3979S0O0.box = b := Option.some.inj (sourceP783L3979S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0035.rowP783L3979S0O0 p w inside
  · subst k
    have same : P783L3979S1O0.box = b := Option.some.inj (sourceP783L3979S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0035.rowP783L3979S1O0 p w inside
  · subst k
    have same : P783L3979S2O0.box = b := Option.some.inj (sourceP783L3979S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0035.rowP783L3979S2O0 p w inside
  · subst k
    have same : P783L3979S3O0.box = b := Option.some.inj (sourceP783L3979S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0035.rowP783L3979S3O0 p w inside
  · subst k
    have same : P783L3979S4O0.box = b := Option.some.inj (sourceP783L3979S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0035.rowP783L3979S4O0 p w inside
  · subst k
    have same : P783L3979S5O0.box = b := Option.some.inj (sourceP783L3979S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0035.rowP783L3979S5O0 p w inside
  · subst k
    have same : P783L3979S6O0.box = b := Option.some.inj (sourceP783L3979S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0035.rowP783L3979S6O0 p w inside
  · subst k
    have same : P783L4007S0O0.box = b := Option.some.inj (sourceP783L4007S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0035.rowP783L4007S0O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0783Block0035
