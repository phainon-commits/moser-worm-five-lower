import Cloud.Route.Crop.AppliedLinksPart0783Block0003
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0783Block0003
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((783,269,2,0),P783L269S2O0.box),((783,269,3,0),P783L269S3O0.box),((783,269,4,0),P783L269S4O0.box),((783,269,5,0),P783L269S5O0.box),((783,269,6,0),P783L269S6O0.box),((783,269,7,0),P783L269S7O0.box),((783,269,8,0),P783L269S8O0.box),((783,438,2,0),P783L438S2O0.box),((783,438,4,0),P783L438S4O0.box),((783,438,6,0),P783L438S6O0.box),((783,438,8,0),P783L438S8O0.box),((783,438,10,0),P783L438S10O0.box),((783,438,12,0),P783L438S12O0.box),((783,536,0,0),P783L536S0O0.box),((783,536,1,0),P783L536S1O0.box),((783,632,0,0),P783L632S0O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP783L269S2O0 : source (783,269,2,0) = some P783L269S2O0.box := by decide +kernel
theorem sourceP783L269S3O0 : source (783,269,3,0) = some P783L269S3O0.box := by decide +kernel
theorem sourceP783L269S4O0 : source (783,269,4,0) = some P783L269S4O0.box := by decide +kernel
theorem sourceP783L269S5O0 : source (783,269,5,0) = some P783L269S5O0.box := by decide +kernel
theorem sourceP783L269S6O0 : source (783,269,6,0) = some P783L269S6O0.box := by decide +kernel
theorem sourceP783L269S7O0 : source (783,269,7,0) = some P783L269S7O0.box := by decide +kernel
theorem sourceP783L269S8O0 : source (783,269,8,0) = some P783L269S8O0.box := by decide +kernel
theorem sourceP783L438S2O0 : source (783,438,2,0) = some P783L438S2O0.box := by decide +kernel
theorem sourceP783L438S4O0 : source (783,438,4,0) = some P783L438S4O0.box := by decide +kernel
theorem sourceP783L438S6O0 : source (783,438,6,0) = some P783L438S6O0.box := by decide +kernel
theorem sourceP783L438S8O0 : source (783,438,8,0) = some P783L438S8O0.box := by decide +kernel
theorem sourceP783L438S10O0 : source (783,438,10,0) = some P783L438S10O0.box := by decide +kernel
theorem sourceP783L438S12O0 : source (783,438,12,0) = some P783L438S12O0.box := by decide +kernel
theorem sourceP783L536S0O0 : source (783,536,0,0) = some P783L536S0O0.box := by decide +kernel
theorem sourceP783L536S1O0 : source (783,536,1,0) = some P783L536S1O0.box := by decide +kernel
theorem sourceP783L632S0O0 : source (783,632,0,0) = some P783L632S0O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (783,269,2,0) ∨ k = (783,269,3,0) ∨ k = (783,269,4,0) ∨ k = (783,269,5,0) ∨ k = (783,269,6,0) ∨ k = (783,269,7,0) ∨ k = (783,269,8,0) ∨ k = (783,438,2,0) ∨ k = (783,438,4,0) ∨ k = (783,438,6,0) ∨ k = (783,438,8,0) ∨ k = (783,438,10,0) ∨ k = (783,438,12,0) ∨ k = (783,536,0,0) ∨ k = (783,536,1,0) ∨ k = (783,632,0,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0783.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P783L269S2O0.box = b := Option.some.inj (sourceP783L269S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0003.rowP783L269S2O0 p w inside
  · subst k
    have same : P783L269S3O0.box = b := Option.some.inj (sourceP783L269S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0003.rowP783L269S3O0 p w inside
  · subst k
    have same : P783L269S4O0.box = b := Option.some.inj (sourceP783L269S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0003.rowP783L269S4O0 p w inside
  · subst k
    have same : P783L269S5O0.box = b := Option.some.inj (sourceP783L269S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0003.rowP783L269S5O0 p w inside
  · subst k
    have same : P783L269S6O0.box = b := Option.some.inj (sourceP783L269S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0003.rowP783L269S6O0 p w inside
  · subst k
    have same : P783L269S7O0.box = b := Option.some.inj (sourceP783L269S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0003.rowP783L269S7O0 p w inside
  · subst k
    have same : P783L269S8O0.box = b := Option.some.inj (sourceP783L269S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0003.rowP783L269S8O0 p w inside
  · subst k
    have same : P783L438S2O0.box = b := Option.some.inj (sourceP783L438S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0003.rowP783L438S2O0 p w inside
  · subst k
    have same : P783L438S4O0.box = b := Option.some.inj (sourceP783L438S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0003.rowP783L438S4O0 p w inside
  · subst k
    have same : P783L438S6O0.box = b := Option.some.inj (sourceP783L438S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0003.rowP783L438S6O0 p w inside
  · subst k
    have same : P783L438S8O0.box = b := Option.some.inj (sourceP783L438S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0003.rowP783L438S8O0 p w inside
  · subst k
    have same : P783L438S10O0.box = b := Option.some.inj (sourceP783L438S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0003.rowP783L438S10O0 p w inside
  · subst k
    have same : P783L438S12O0.box = b := Option.some.inj (sourceP783L438S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0003.rowP783L438S12O0 p w inside
  · subst k
    have same : P783L536S0O0.box = b := Option.some.inj (sourceP783L536S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0003.rowP783L536S0O0 p w inside
  · subst k
    have same : P783L536S1O0.box = b := Option.some.inj (sourceP783L536S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0003.rowP783L536S1O0 p w inside
  · subst k
    have same : P783L632S0O0.box = b := Option.some.inj (sourceP783L632S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0003.rowP783L632S0O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0783Block0003
