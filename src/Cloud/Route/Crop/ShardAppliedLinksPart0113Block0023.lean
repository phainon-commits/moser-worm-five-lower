import Cloud.Route.Crop.AppliedLinksPart0113Block0023
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0113Block0023
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((113,2199,8,0),P113L2199S8O0.box),((113,2199,9,0),P113L2199S9O0.box),((113,2279,0,0),P113L2279S0O0.box),((113,2354,0,0),P113L2354S0O0.box),((113,2354,1,0),P113L2354S1O0.box),((113,2356,0,0),P113L2356S0O0.box),((113,2358,0,0),P113L2358S0O0.box),((113,2358,5,0),P113L2358S5O0.box),((113,2358,6,0),P113L2358S6O0.box),((113,2358,7,0),P113L2358S7O0.box),((113,2358,8,0),P113L2358S8O0.box),((113,2541,3,0),P113L2541S3O0.box),((113,2563,10,0),P113L2563S10O0.box),((113,2563,15,0),P113L2563S15O0.box),((113,2647,2,0),P113L2647S2O0.box),((113,2650,0,0),P113L2650S0O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP113L2199S8O0 : source (113,2199,8,0) = some P113L2199S8O0.box := by decide +kernel
theorem sourceP113L2199S9O0 : source (113,2199,9,0) = some P113L2199S9O0.box := by decide +kernel
theorem sourceP113L2279S0O0 : source (113,2279,0,0) = some P113L2279S0O0.box := by decide +kernel
theorem sourceP113L2354S0O0 : source (113,2354,0,0) = some P113L2354S0O0.box := by decide +kernel
theorem sourceP113L2354S1O0 : source (113,2354,1,0) = some P113L2354S1O0.box := by decide +kernel
theorem sourceP113L2356S0O0 : source (113,2356,0,0) = some P113L2356S0O0.box := by decide +kernel
theorem sourceP113L2358S0O0 : source (113,2358,0,0) = some P113L2358S0O0.box := by decide +kernel
theorem sourceP113L2358S5O0 : source (113,2358,5,0) = some P113L2358S5O0.box := by decide +kernel
theorem sourceP113L2358S6O0 : source (113,2358,6,0) = some P113L2358S6O0.box := by decide +kernel
theorem sourceP113L2358S7O0 : source (113,2358,7,0) = some P113L2358S7O0.box := by decide +kernel
theorem sourceP113L2358S8O0 : source (113,2358,8,0) = some P113L2358S8O0.box := by decide +kernel
theorem sourceP113L2541S3O0 : source (113,2541,3,0) = some P113L2541S3O0.box := by decide +kernel
theorem sourceP113L2563S10O0 : source (113,2563,10,0) = some P113L2563S10O0.box := by decide +kernel
theorem sourceP113L2563S15O0 : source (113,2563,15,0) = some P113L2563S15O0.box := by decide +kernel
theorem sourceP113L2647S2O0 : source (113,2647,2,0) = some P113L2647S2O0.box := by decide +kernel
theorem sourceP113L2650S0O0 : source (113,2650,0,0) = some P113L2650S0O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (113,2199,8,0) ∨ k = (113,2199,9,0) ∨ k = (113,2279,0,0) ∨ k = (113,2354,0,0) ∨ k = (113,2354,1,0) ∨ k = (113,2356,0,0) ∨ k = (113,2358,0,0) ∨ k = (113,2358,5,0) ∨ k = (113,2358,6,0) ∨ k = (113,2358,7,0) ∨ k = (113,2358,8,0) ∨ k = (113,2541,3,0) ∨ k = (113,2563,10,0) ∨ k = (113,2563,15,0) ∨ k = (113,2647,2,0) ∨ k = (113,2650,0,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0113.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P113L2199S8O0.box = b := Option.some.inj (sourceP113L2199S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0023.rowP113L2199S8O0 p w inside
  · subst k
    have same : P113L2199S9O0.box = b := Option.some.inj (sourceP113L2199S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0023.rowP113L2199S9O0 p w inside
  · subst k
    have same : P113L2279S0O0.box = b := Option.some.inj (sourceP113L2279S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0023.rowP113L2279S0O0 p w inside
  · subst k
    have same : P113L2354S0O0.box = b := Option.some.inj (sourceP113L2354S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0023.rowP113L2354S0O0 p w inside
  · subst k
    have same : P113L2354S1O0.box = b := Option.some.inj (sourceP113L2354S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0023.rowP113L2354S1O0 p w inside
  · subst k
    have same : P113L2356S0O0.box = b := Option.some.inj (sourceP113L2356S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0023.rowP113L2356S0O0 p w inside
  · subst k
    have same : P113L2358S0O0.box = b := Option.some.inj (sourceP113L2358S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0023.rowP113L2358S0O0 p w inside
  · subst k
    have same : P113L2358S5O0.box = b := Option.some.inj (sourceP113L2358S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0023.rowP113L2358S5O0 p w inside
  · subst k
    have same : P113L2358S6O0.box = b := Option.some.inj (sourceP113L2358S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0023.rowP113L2358S6O0 p w inside
  · subst k
    have same : P113L2358S7O0.box = b := Option.some.inj (sourceP113L2358S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0023.rowP113L2358S7O0 p w inside
  · subst k
    have same : P113L2358S8O0.box = b := Option.some.inj (sourceP113L2358S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0023.rowP113L2358S8O0 p w inside
  · subst k
    have same : P113L2541S3O0.box = b := Option.some.inj (sourceP113L2541S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0023.rowP113L2541S3O0 p w inside
  · subst k
    have same : P113L2563S10O0.box = b := Option.some.inj (sourceP113L2563S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0023.rowP113L2563S10O0 p w inside
  · subst k
    have same : P113L2563S15O0.box = b := Option.some.inj (sourceP113L2563S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0023.rowP113L2563S15O0 p w inside
  · subst k
    have same : P113L2647S2O0.box = b := Option.some.inj (sourceP113L2647S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0023.rowP113L2647S2O0 p w inside
  · subst k
    have same : P113L2650S0O0.box = b := Option.some.inj (sourceP113L2650S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0023.rowP113L2650S0O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0113Block0023
