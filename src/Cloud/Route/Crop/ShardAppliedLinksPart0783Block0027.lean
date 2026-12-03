import Cloud.Route.Crop.AppliedLinksPart0783Block0027
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0783Block0027
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((783,2346,4,0),P783L2346S4O0.box),((783,2346,10,0),P783L2346S10O0.box),((783,2348,5,0),P783L2348S5O0.box),((783,2348,6,0),P783L2348S6O0.box),((783,2348,7,0),P783L2348S7O0.box),((783,2471,0,0),P783L2471S0O0.box),((783,2471,1,0),P783L2471S1O0.box),((783,2493,1,0),P783L2493S1O0.box),((783,2793,0,0),P783L2793S0O0.box),((783,2912,0,0),P783L2912S0O0.box),((783,2912,1,0),P783L2912S1O0.box),((783,2989,1,0),P783L2989S1O0.box),((783,3029,0,0),P783L3029S0O0.box),((783,3029,1,0),P783L3029S1O0.box),((783,3029,2,0),P783L3029S2O0.box),((783,3029,3,0),P783L3029S3O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP783L2346S4O0 : source (783,2346,4,0) = some P783L2346S4O0.box := by decide +kernel
theorem sourceP783L2346S10O0 : source (783,2346,10,0) = some P783L2346S10O0.box := by decide +kernel
theorem sourceP783L2348S5O0 : source (783,2348,5,0) = some P783L2348S5O0.box := by decide +kernel
theorem sourceP783L2348S6O0 : source (783,2348,6,0) = some P783L2348S6O0.box := by decide +kernel
theorem sourceP783L2348S7O0 : source (783,2348,7,0) = some P783L2348S7O0.box := by decide +kernel
theorem sourceP783L2471S0O0 : source (783,2471,0,0) = some P783L2471S0O0.box := by decide +kernel
theorem sourceP783L2471S1O0 : source (783,2471,1,0) = some P783L2471S1O0.box := by decide +kernel
theorem sourceP783L2493S1O0 : source (783,2493,1,0) = some P783L2493S1O0.box := by decide +kernel
theorem sourceP783L2793S0O0 : source (783,2793,0,0) = some P783L2793S0O0.box := by decide +kernel
theorem sourceP783L2912S0O0 : source (783,2912,0,0) = some P783L2912S0O0.box := by decide +kernel
theorem sourceP783L2912S1O0 : source (783,2912,1,0) = some P783L2912S1O0.box := by decide +kernel
theorem sourceP783L2989S1O0 : source (783,2989,1,0) = some P783L2989S1O0.box := by decide +kernel
theorem sourceP783L3029S0O0 : source (783,3029,0,0) = some P783L3029S0O0.box := by decide +kernel
theorem sourceP783L3029S1O0 : source (783,3029,1,0) = some P783L3029S1O0.box := by decide +kernel
theorem sourceP783L3029S2O0 : source (783,3029,2,0) = some P783L3029S2O0.box := by decide +kernel
theorem sourceP783L3029S3O0 : source (783,3029,3,0) = some P783L3029S3O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (783,2346,4,0) ∨ k = (783,2346,10,0) ∨ k = (783,2348,5,0) ∨ k = (783,2348,6,0) ∨ k = (783,2348,7,0) ∨ k = (783,2471,0,0) ∨ k = (783,2471,1,0) ∨ k = (783,2493,1,0) ∨ k = (783,2793,0,0) ∨ k = (783,2912,0,0) ∨ k = (783,2912,1,0) ∨ k = (783,2989,1,0) ∨ k = (783,3029,0,0) ∨ k = (783,3029,1,0) ∨ k = (783,3029,2,0) ∨ k = (783,3029,3,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0783.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P783L2346S4O0.box = b := Option.some.inj (sourceP783L2346S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0027.rowP783L2346S4O0 p w inside
  · subst k
    have same : P783L2346S10O0.box = b := Option.some.inj (sourceP783L2346S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0027.rowP783L2346S10O0 p w inside
  · subst k
    have same : P783L2348S5O0.box = b := Option.some.inj (sourceP783L2348S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0027.rowP783L2348S5O0 p w inside
  · subst k
    have same : P783L2348S6O0.box = b := Option.some.inj (sourceP783L2348S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0027.rowP783L2348S6O0 p w inside
  · subst k
    have same : P783L2348S7O0.box = b := Option.some.inj (sourceP783L2348S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0027.rowP783L2348S7O0 p w inside
  · subst k
    have same : P783L2471S0O0.box = b := Option.some.inj (sourceP783L2471S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0027.rowP783L2471S0O0 p w inside
  · subst k
    have same : P783L2471S1O0.box = b := Option.some.inj (sourceP783L2471S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0027.rowP783L2471S1O0 p w inside
  · subst k
    have same : P783L2493S1O0.box = b := Option.some.inj (sourceP783L2493S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0027.rowP783L2493S1O0 p w inside
  · subst k
    have same : P783L2793S0O0.box = b := Option.some.inj (sourceP783L2793S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0027.rowP783L2793S0O0 p w inside
  · subst k
    have same : P783L2912S0O0.box = b := Option.some.inj (sourceP783L2912S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0027.rowP783L2912S0O0 p w inside
  · subst k
    have same : P783L2912S1O0.box = b := Option.some.inj (sourceP783L2912S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0027.rowP783L2912S1O0 p w inside
  · subst k
    have same : P783L2989S1O0.box = b := Option.some.inj (sourceP783L2989S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0027.rowP783L2989S1O0 p w inside
  · subst k
    have same : P783L3029S0O0.box = b := Option.some.inj (sourceP783L3029S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0027.rowP783L3029S0O0 p w inside
  · subst k
    have same : P783L3029S1O0.box = b := Option.some.inj (sourceP783L3029S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0027.rowP783L3029S1O0 p w inside
  · subst k
    have same : P783L3029S2O0.box = b := Option.some.inj (sourceP783L3029S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0027.rowP783L3029S2O0 p w inside
  · subst k
    have same : P783L3029S3O0.box = b := Option.some.inj (sourceP783L3029S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0027.rowP783L3029S3O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0783Block0027
