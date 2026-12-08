import Cloud.Route.Crop.AppliedLinksPart0783Block0022
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0783Block0022
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((783,2034,12,0),P783L2034S12O0.box),((783,2034,13,0),P783L2034S13O0.box),((783,2034,14,0),P783L2034S14O0.box),((783,2034,15,0),P783L2034S15O0.box),((783,2038,0,0),P783L2038S0O0.box),((783,2038,2,0),P783L2038S2O0.box),((783,2038,4,0),P783L2038S4O0.box),((783,2038,5,0),P783L2038S5O0.box),((783,2038,6,0),P783L2038S6O0.box),((783,2038,9,0),P783L2038S9O0.box),((783,2040,0,0),P783L2040S0O0.box),((783,2040,1,0),P783L2040S1O0.box),((783,2043,0,0),P783L2043S0O0.box),((783,2043,1,0),P783L2043S1O0.box),((783,2043,2,0),P783L2043S2O0.box),((783,2043,3,0),P783L2043S3O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP783L2034S12O0 : source (783,2034,12,0) = some P783L2034S12O0.box := by decide +kernel
theorem sourceP783L2034S13O0 : source (783,2034,13,0) = some P783L2034S13O0.box := by decide +kernel
theorem sourceP783L2034S14O0 : source (783,2034,14,0) = some P783L2034S14O0.box := by decide +kernel
theorem sourceP783L2034S15O0 : source (783,2034,15,0) = some P783L2034S15O0.box := by decide +kernel
theorem sourceP783L2038S0O0 : source (783,2038,0,0) = some P783L2038S0O0.box := by decide +kernel
theorem sourceP783L2038S2O0 : source (783,2038,2,0) = some P783L2038S2O0.box := by decide +kernel
theorem sourceP783L2038S4O0 : source (783,2038,4,0) = some P783L2038S4O0.box := by decide +kernel
theorem sourceP783L2038S5O0 : source (783,2038,5,0) = some P783L2038S5O0.box := by decide +kernel
theorem sourceP783L2038S6O0 : source (783,2038,6,0) = some P783L2038S6O0.box := by decide +kernel
theorem sourceP783L2038S9O0 : source (783,2038,9,0) = some P783L2038S9O0.box := by decide +kernel
theorem sourceP783L2040S0O0 : source (783,2040,0,0) = some P783L2040S0O0.box := by decide +kernel
theorem sourceP783L2040S1O0 : source (783,2040,1,0) = some P783L2040S1O0.box := by decide +kernel
theorem sourceP783L2043S0O0 : source (783,2043,0,0) = some P783L2043S0O0.box := by decide +kernel
theorem sourceP783L2043S1O0 : source (783,2043,1,0) = some P783L2043S1O0.box := by decide +kernel
theorem sourceP783L2043S2O0 : source (783,2043,2,0) = some P783L2043S2O0.box := by decide +kernel
theorem sourceP783L2043S3O0 : source (783,2043,3,0) = some P783L2043S3O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (783,2034,12,0) ∨ k = (783,2034,13,0) ∨ k = (783,2034,14,0) ∨ k = (783,2034,15,0) ∨ k = (783,2038,0,0) ∨ k = (783,2038,2,0) ∨ k = (783,2038,4,0) ∨ k = (783,2038,5,0) ∨ k = (783,2038,6,0) ∨ k = (783,2038,9,0) ∨ k = (783,2040,0,0) ∨ k = (783,2040,1,0) ∨ k = (783,2043,0,0) ∨ k = (783,2043,1,0) ∨ k = (783,2043,2,0) ∨ k = (783,2043,3,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0783.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P783L2034S12O0.box = b := Option.some.inj (sourceP783L2034S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0022.rowP783L2034S12O0 p w inside
  · subst k
    have same : P783L2034S13O0.box = b := Option.some.inj (sourceP783L2034S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0022.rowP783L2034S13O0 p w inside
  · subst k
    have same : P783L2034S14O0.box = b := Option.some.inj (sourceP783L2034S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0022.rowP783L2034S14O0 p w inside
  · subst k
    have same : P783L2034S15O0.box = b := Option.some.inj (sourceP783L2034S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0022.rowP783L2034S15O0 p w inside
  · subst k
    have same : P783L2038S0O0.box = b := Option.some.inj (sourceP783L2038S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0022.rowP783L2038S0O0 p w inside
  · subst k
    have same : P783L2038S2O0.box = b := Option.some.inj (sourceP783L2038S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0022.rowP783L2038S2O0 p w inside
  · subst k
    have same : P783L2038S4O0.box = b := Option.some.inj (sourceP783L2038S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0022.rowP783L2038S4O0 p w inside
  · subst k
    have same : P783L2038S5O0.box = b := Option.some.inj (sourceP783L2038S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0022.rowP783L2038S5O0 p w inside
  · subst k
    have same : P783L2038S6O0.box = b := Option.some.inj (sourceP783L2038S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0022.rowP783L2038S6O0 p w inside
  · subst k
    have same : P783L2038S9O0.box = b := Option.some.inj (sourceP783L2038S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0022.rowP783L2038S9O0 p w inside
  · subst k
    have same : P783L2040S0O0.box = b := Option.some.inj (sourceP783L2040S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0022.rowP783L2040S0O0 p w inside
  · subst k
    have same : P783L2040S1O0.box = b := Option.some.inj (sourceP783L2040S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0022.rowP783L2040S1O0 p w inside
  · subst k
    have same : P783L2043S0O0.box = b := Option.some.inj (sourceP783L2043S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0022.rowP783L2043S0O0 p w inside
  · subst k
    have same : P783L2043S1O0.box = b := Option.some.inj (sourceP783L2043S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0022.rowP783L2043S1O0 p w inside
  · subst k
    have same : P783L2043S2O0.box = b := Option.some.inj (sourceP783L2043S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0022.rowP783L2043S2O0 p w inside
  · subst k
    have same : P783L2043S3O0.box = b := Option.some.inj (sourceP783L2043S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0022.rowP783L2043S3O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0783Block0022
