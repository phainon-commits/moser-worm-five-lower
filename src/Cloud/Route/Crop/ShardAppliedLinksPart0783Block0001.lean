import Cloud.Route.Crop.AppliedLinksPart0783Block0001
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0783Block0001
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((783,219,3,0),P783L219S3O0.box),((783,219,5,0),P783L219S5O0.box),((783,219,6,0),P783L219S6O0.box),((783,238,0,0),P783L238S0O0.box),((783,238,1,0),P783L238S1O0.box),((783,238,2,0),P783L238S2O0.box),((783,238,3,0),P783L238S3O0.box),((783,238,4,0),P783L238S4O0.box),((783,238,5,0),P783L238S5O0.box),((783,238,6,0),P783L238S6O0.box),((783,238,7,0),P783L238S7O0.box),((783,238,9,0),P783L238S9O0.box),((783,238,12,0),P783L238S12O0.box),((783,247,0,0),P783L247S0O0.box),((783,247,1,0),P783L247S1O0.box),((783,247,2,0),P783L247S2O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP783L219S3O0 : source (783,219,3,0) = some P783L219S3O0.box := by decide +kernel
theorem sourceP783L219S5O0 : source (783,219,5,0) = some P783L219S5O0.box := by decide +kernel
theorem sourceP783L219S6O0 : source (783,219,6,0) = some P783L219S6O0.box := by decide +kernel
theorem sourceP783L238S0O0 : source (783,238,0,0) = some P783L238S0O0.box := by decide +kernel
theorem sourceP783L238S1O0 : source (783,238,1,0) = some P783L238S1O0.box := by decide +kernel
theorem sourceP783L238S2O0 : source (783,238,2,0) = some P783L238S2O0.box := by decide +kernel
theorem sourceP783L238S3O0 : source (783,238,3,0) = some P783L238S3O0.box := by decide +kernel
theorem sourceP783L238S4O0 : source (783,238,4,0) = some P783L238S4O0.box := by decide +kernel
theorem sourceP783L238S5O0 : source (783,238,5,0) = some P783L238S5O0.box := by decide +kernel
theorem sourceP783L238S6O0 : source (783,238,6,0) = some P783L238S6O0.box := by decide +kernel
theorem sourceP783L238S7O0 : source (783,238,7,0) = some P783L238S7O0.box := by decide +kernel
theorem sourceP783L238S9O0 : source (783,238,9,0) = some P783L238S9O0.box := by decide +kernel
theorem sourceP783L238S12O0 : source (783,238,12,0) = some P783L238S12O0.box := by decide +kernel
theorem sourceP783L247S0O0 : source (783,247,0,0) = some P783L247S0O0.box := by decide +kernel
theorem sourceP783L247S1O0 : source (783,247,1,0) = some P783L247S1O0.box := by decide +kernel
theorem sourceP783L247S2O0 : source (783,247,2,0) = some P783L247S2O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (783,219,3,0) ∨ k = (783,219,5,0) ∨ k = (783,219,6,0) ∨ k = (783,238,0,0) ∨ k = (783,238,1,0) ∨ k = (783,238,2,0) ∨ k = (783,238,3,0) ∨ k = (783,238,4,0) ∨ k = (783,238,5,0) ∨ k = (783,238,6,0) ∨ k = (783,238,7,0) ∨ k = (783,238,9,0) ∨ k = (783,238,12,0) ∨ k = (783,247,0,0) ∨ k = (783,247,1,0) ∨ k = (783,247,2,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0783.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P783L219S3O0.box = b := Option.some.inj (sourceP783L219S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0001.rowP783L219S3O0 p w inside
  · subst k
    have same : P783L219S5O0.box = b := Option.some.inj (sourceP783L219S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0001.rowP783L219S5O0 p w inside
  · subst k
    have same : P783L219S6O0.box = b := Option.some.inj (sourceP783L219S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0001.rowP783L219S6O0 p w inside
  · subst k
    have same : P783L238S0O0.box = b := Option.some.inj (sourceP783L238S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0001.rowP783L238S0O0 p w inside
  · subst k
    have same : P783L238S1O0.box = b := Option.some.inj (sourceP783L238S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0001.rowP783L238S1O0 p w inside
  · subst k
    have same : P783L238S2O0.box = b := Option.some.inj (sourceP783L238S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0001.rowP783L238S2O0 p w inside
  · subst k
    have same : P783L238S3O0.box = b := Option.some.inj (sourceP783L238S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0001.rowP783L238S3O0 p w inside
  · subst k
    have same : P783L238S4O0.box = b := Option.some.inj (sourceP783L238S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0001.rowP783L238S4O0 p w inside
  · subst k
    have same : P783L238S5O0.box = b := Option.some.inj (sourceP783L238S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0001.rowP783L238S5O0 p w inside
  · subst k
    have same : P783L238S6O0.box = b := Option.some.inj (sourceP783L238S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0001.rowP783L238S6O0 p w inside
  · subst k
    have same : P783L238S7O0.box = b := Option.some.inj (sourceP783L238S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0001.rowP783L238S7O0 p w inside
  · subst k
    have same : P783L238S9O0.box = b := Option.some.inj (sourceP783L238S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0001.rowP783L238S9O0 p w inside
  · subst k
    have same : P783L238S12O0.box = b := Option.some.inj (sourceP783L238S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0001.rowP783L238S12O0 p w inside
  · subst k
    have same : P783L247S0O0.box = b := Option.some.inj (sourceP783L247S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0001.rowP783L247S0O0 p w inside
  · subst k
    have same : P783L247S1O0.box = b := Option.some.inj (sourceP783L247S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0001.rowP783L247S1O0 p w inside
  · subst k
    have same : P783L247S2O0.box = b := Option.some.inj (sourceP783L247S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0001.rowP783L247S2O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0783Block0001
