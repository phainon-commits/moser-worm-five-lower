import Cloud.Route.Crop.AppliedLinksPart0113Block0024
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0113Block0024
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((113,2650,1,0),P113L2650S1O0.box),((113,2650,2,0),P113L2650S2O0.box),((113,2650,3,0),P113L2650S3O0.box),((113,2650,8,0),P113L2650S8O0.box),((113,2668,0,0),P113L2668S0O0.box),((113,2668,1,0),P113L2668S1O0.box),((113,2670,4,0),P113L2670S4O0.box),((113,2673,1,0),P113L2673S1O0.box),((113,2673,4,0),P113L2673S4O0.box),((113,2674,0,0),P113L2674S0O0.box),((113,2674,1,0),P113L2674S1O0.box),((113,2674,6,0),P113L2674S6O0.box),((113,2693,1,0),P113L2693S1O0.box),((113,2783,0,0),P113L2783S0O0.box),((113,2783,1,0),P113L2783S1O0.box),((113,2783,2,0),P113L2783S2O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP113L2650S1O0 : source (113,2650,1,0) = some P113L2650S1O0.box := by decide +kernel
theorem sourceP113L2650S2O0 : source (113,2650,2,0) = some P113L2650S2O0.box := by decide +kernel
theorem sourceP113L2650S3O0 : source (113,2650,3,0) = some P113L2650S3O0.box := by decide +kernel
theorem sourceP113L2650S8O0 : source (113,2650,8,0) = some P113L2650S8O0.box := by decide +kernel
theorem sourceP113L2668S0O0 : source (113,2668,0,0) = some P113L2668S0O0.box := by decide +kernel
theorem sourceP113L2668S1O0 : source (113,2668,1,0) = some P113L2668S1O0.box := by decide +kernel
theorem sourceP113L2670S4O0 : source (113,2670,4,0) = some P113L2670S4O0.box := by decide +kernel
theorem sourceP113L2673S1O0 : source (113,2673,1,0) = some P113L2673S1O0.box := by decide +kernel
theorem sourceP113L2673S4O0 : source (113,2673,4,0) = some P113L2673S4O0.box := by decide +kernel
theorem sourceP113L2674S0O0 : source (113,2674,0,0) = some P113L2674S0O0.box := by decide +kernel
theorem sourceP113L2674S1O0 : source (113,2674,1,0) = some P113L2674S1O0.box := by decide +kernel
theorem sourceP113L2674S6O0 : source (113,2674,6,0) = some P113L2674S6O0.box := by decide +kernel
theorem sourceP113L2693S1O0 : source (113,2693,1,0) = some P113L2693S1O0.box := by decide +kernel
theorem sourceP113L2783S0O0 : source (113,2783,0,0) = some P113L2783S0O0.box := by decide +kernel
theorem sourceP113L2783S1O0 : source (113,2783,1,0) = some P113L2783S1O0.box := by decide +kernel
theorem sourceP113L2783S2O0 : source (113,2783,2,0) = some P113L2783S2O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (113,2650,1,0) ∨ k = (113,2650,2,0) ∨ k = (113,2650,3,0) ∨ k = (113,2650,8,0) ∨ k = (113,2668,0,0) ∨ k = (113,2668,1,0) ∨ k = (113,2670,4,0) ∨ k = (113,2673,1,0) ∨ k = (113,2673,4,0) ∨ k = (113,2674,0,0) ∨ k = (113,2674,1,0) ∨ k = (113,2674,6,0) ∨ k = (113,2693,1,0) ∨ k = (113,2783,0,0) ∨ k = (113,2783,1,0) ∨ k = (113,2783,2,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0113.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P113L2650S1O0.box = b := Option.some.inj (sourceP113L2650S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0024.rowP113L2650S1O0 p w inside
  · subst k
    have same : P113L2650S2O0.box = b := Option.some.inj (sourceP113L2650S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0024.rowP113L2650S2O0 p w inside
  · subst k
    have same : P113L2650S3O0.box = b := Option.some.inj (sourceP113L2650S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0024.rowP113L2650S3O0 p w inside
  · subst k
    have same : P113L2650S8O0.box = b := Option.some.inj (sourceP113L2650S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0024.rowP113L2650S8O0 p w inside
  · subst k
    have same : P113L2668S0O0.box = b := Option.some.inj (sourceP113L2668S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0024.rowP113L2668S0O0 p w inside
  · subst k
    have same : P113L2668S1O0.box = b := Option.some.inj (sourceP113L2668S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0024.rowP113L2668S1O0 p w inside
  · subst k
    have same : P113L2670S4O0.box = b := Option.some.inj (sourceP113L2670S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0024.rowP113L2670S4O0 p w inside
  · subst k
    have same : P113L2673S1O0.box = b := Option.some.inj (sourceP113L2673S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0024.rowP113L2673S1O0 p w inside
  · subst k
    have same : P113L2673S4O0.box = b := Option.some.inj (sourceP113L2673S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0024.rowP113L2673S4O0 p w inside
  · subst k
    have same : P113L2674S0O0.box = b := Option.some.inj (sourceP113L2674S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0024.rowP113L2674S0O0 p w inside
  · subst k
    have same : P113L2674S1O0.box = b := Option.some.inj (sourceP113L2674S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0024.rowP113L2674S1O0 p w inside
  · subst k
    have same : P113L2674S6O0.box = b := Option.some.inj (sourceP113L2674S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0024.rowP113L2674S6O0 p w inside
  · subst k
    have same : P113L2693S1O0.box = b := Option.some.inj (sourceP113L2693S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0024.rowP113L2693S1O0 p w inside
  · subst k
    have same : P113L2783S0O0.box = b := Option.some.inj (sourceP113L2783S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0024.rowP113L2783S0O0 p w inside
  · subst k
    have same : P113L2783S1O0.box = b := Option.some.inj (sourceP113L2783S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0024.rowP113L2783S1O0 p w inside
  · subst k
    have same : P113L2783S2O0.box = b := Option.some.inj (sourceP113L2783S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0024.rowP113L2783S2O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0113Block0024
