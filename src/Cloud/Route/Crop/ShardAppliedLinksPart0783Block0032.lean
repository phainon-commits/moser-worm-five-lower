import Cloud.Route.Crop.AppliedLinksPart0783Block0032
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0783Block0032
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((783,3744,0,0),P783L3744S0O0.box),((783,3744,1,0),P783L3744S1O0.box),((783,3744,2,0),P783L3744S2O0.box),((783,3744,6,0),P783L3744S6O0.box),((783,3744,8,0),P783L3744S8O0.box),((783,3744,9,0),P783L3744S9O0.box),((783,3744,10,0),P783L3744S10O0.box),((783,3752,0,0),P783L3752S0O0.box),((783,3757,0,0),P783L3757S0O0.box),((783,3757,1,0),P783L3757S1O0.box),((783,3757,2,0),P783L3757S2O0.box),((783,3757,8,0),P783L3757S8O0.box),((783,3757,15,0),P783L3757S15O0.box),((783,3757,17,0),P783L3757S17O0.box),((783,3795,0,0),P783L3795S0O0.box),((783,3795,1,0),P783L3795S1O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP783L3744S0O0 : source (783,3744,0,0) = some P783L3744S0O0.box := by decide +kernel
theorem sourceP783L3744S1O0 : source (783,3744,1,0) = some P783L3744S1O0.box := by decide +kernel
theorem sourceP783L3744S2O0 : source (783,3744,2,0) = some P783L3744S2O0.box := by decide +kernel
theorem sourceP783L3744S6O0 : source (783,3744,6,0) = some P783L3744S6O0.box := by decide +kernel
theorem sourceP783L3744S8O0 : source (783,3744,8,0) = some P783L3744S8O0.box := by decide +kernel
theorem sourceP783L3744S9O0 : source (783,3744,9,0) = some P783L3744S9O0.box := by decide +kernel
theorem sourceP783L3744S10O0 : source (783,3744,10,0) = some P783L3744S10O0.box := by decide +kernel
theorem sourceP783L3752S0O0 : source (783,3752,0,0) = some P783L3752S0O0.box := by decide +kernel
theorem sourceP783L3757S0O0 : source (783,3757,0,0) = some P783L3757S0O0.box := by decide +kernel
theorem sourceP783L3757S1O0 : source (783,3757,1,0) = some P783L3757S1O0.box := by decide +kernel
theorem sourceP783L3757S2O0 : source (783,3757,2,0) = some P783L3757S2O0.box := by decide +kernel
theorem sourceP783L3757S8O0 : source (783,3757,8,0) = some P783L3757S8O0.box := by decide +kernel
theorem sourceP783L3757S15O0 : source (783,3757,15,0) = some P783L3757S15O0.box := by decide +kernel
theorem sourceP783L3757S17O0 : source (783,3757,17,0) = some P783L3757S17O0.box := by decide +kernel
theorem sourceP783L3795S0O0 : source (783,3795,0,0) = some P783L3795S0O0.box := by decide +kernel
theorem sourceP783L3795S1O0 : source (783,3795,1,0) = some P783L3795S1O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (783,3744,0,0) ∨ k = (783,3744,1,0) ∨ k = (783,3744,2,0) ∨ k = (783,3744,6,0) ∨ k = (783,3744,8,0) ∨ k = (783,3744,9,0) ∨ k = (783,3744,10,0) ∨ k = (783,3752,0,0) ∨ k = (783,3757,0,0) ∨ k = (783,3757,1,0) ∨ k = (783,3757,2,0) ∨ k = (783,3757,8,0) ∨ k = (783,3757,15,0) ∨ k = (783,3757,17,0) ∨ k = (783,3795,0,0) ∨ k = (783,3795,1,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0783.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P783L3744S0O0.box = b := Option.some.inj (sourceP783L3744S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0032.rowP783L3744S0O0 p w inside
  · subst k
    have same : P783L3744S1O0.box = b := Option.some.inj (sourceP783L3744S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0032.rowP783L3744S1O0 p w inside
  · subst k
    have same : P783L3744S2O0.box = b := Option.some.inj (sourceP783L3744S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0032.rowP783L3744S2O0 p w inside
  · subst k
    have same : P783L3744S6O0.box = b := Option.some.inj (sourceP783L3744S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0032.rowP783L3744S6O0 p w inside
  · subst k
    have same : P783L3744S8O0.box = b := Option.some.inj (sourceP783L3744S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0032.rowP783L3744S8O0 p w inside
  · subst k
    have same : P783L3744S9O0.box = b := Option.some.inj (sourceP783L3744S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0032.rowP783L3744S9O0 p w inside
  · subst k
    have same : P783L3744S10O0.box = b := Option.some.inj (sourceP783L3744S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0032.rowP783L3744S10O0 p w inside
  · subst k
    have same : P783L3752S0O0.box = b := Option.some.inj (sourceP783L3752S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0032.rowP783L3752S0O0 p w inside
  · subst k
    have same : P783L3757S0O0.box = b := Option.some.inj (sourceP783L3757S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0032.rowP783L3757S0O0 p w inside
  · subst k
    have same : P783L3757S1O0.box = b := Option.some.inj (sourceP783L3757S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0032.rowP783L3757S1O0 p w inside
  · subst k
    have same : P783L3757S2O0.box = b := Option.some.inj (sourceP783L3757S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0032.rowP783L3757S2O0 p w inside
  · subst k
    have same : P783L3757S8O0.box = b := Option.some.inj (sourceP783L3757S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0032.rowP783L3757S8O0 p w inside
  · subst k
    have same : P783L3757S15O0.box = b := Option.some.inj (sourceP783L3757S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0032.rowP783L3757S15O0 p w inside
  · subst k
    have same : P783L3757S17O0.box = b := Option.some.inj (sourceP783L3757S17O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0032.rowP783L3757S17O0 p w inside
  · subst k
    have same : P783L3795S0O0.box = b := Option.some.inj (sourceP783L3795S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0032.rowP783L3795S0O0 p w inside
  · subst k
    have same : P783L3795S1O0.box = b := Option.some.inj (sourceP783L3795S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0032.rowP783L3795S1O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0783Block0032
