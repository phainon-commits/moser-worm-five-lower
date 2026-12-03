import Cloud.Route.Crop.AppliedLinksPart0783Block0046
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0783Block0046
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((783,5794,5,0),P783L5794S5O0.box),((783,5794,6,0),P783L5794S6O0.box),((783,5794,7,0),P783L5794S7O0.box),((783,5794,8,0),P783L5794S8O0.box),((783,5794,9,0),P783L5794S9O0.box),((783,5794,10,0),P783L5794S10O0.box),((783,5794,12,0),P783L5794S12O0.box),((783,5794,14,0),P783L5794S14O0.box),((783,5794,15,0),P783L5794S15O0.box),((783,6132,0,0),P783L6132S0O0.box),((783,6132,1,0),P783L6132S1O0.box),((783,6137,0,0),P783L6137S0O0.box),((783,6137,1,0),P783L6137S1O0.box),((783,6229,0,0),P783L6229S0O0.box),((783,6229,1,0),P783L6229S1O0.box),((783,6229,2,0),P783L6229S2O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP783L5794S5O0 : source (783,5794,5,0) = some P783L5794S5O0.box := by decide +kernel
theorem sourceP783L5794S6O0 : source (783,5794,6,0) = some P783L5794S6O0.box := by decide +kernel
theorem sourceP783L5794S7O0 : source (783,5794,7,0) = some P783L5794S7O0.box := by decide +kernel
theorem sourceP783L5794S8O0 : source (783,5794,8,0) = some P783L5794S8O0.box := by decide +kernel
theorem sourceP783L5794S9O0 : source (783,5794,9,0) = some P783L5794S9O0.box := by decide +kernel
theorem sourceP783L5794S10O0 : source (783,5794,10,0) = some P783L5794S10O0.box := by decide +kernel
theorem sourceP783L5794S12O0 : source (783,5794,12,0) = some P783L5794S12O0.box := by decide +kernel
theorem sourceP783L5794S14O0 : source (783,5794,14,0) = some P783L5794S14O0.box := by decide +kernel
theorem sourceP783L5794S15O0 : source (783,5794,15,0) = some P783L5794S15O0.box := by decide +kernel
theorem sourceP783L6132S0O0 : source (783,6132,0,0) = some P783L6132S0O0.box := by decide +kernel
theorem sourceP783L6132S1O0 : source (783,6132,1,0) = some P783L6132S1O0.box := by decide +kernel
theorem sourceP783L6137S0O0 : source (783,6137,0,0) = some P783L6137S0O0.box := by decide +kernel
theorem sourceP783L6137S1O0 : source (783,6137,1,0) = some P783L6137S1O0.box := by decide +kernel
theorem sourceP783L6229S0O0 : source (783,6229,0,0) = some P783L6229S0O0.box := by decide +kernel
theorem sourceP783L6229S1O0 : source (783,6229,1,0) = some P783L6229S1O0.box := by decide +kernel
theorem sourceP783L6229S2O0 : source (783,6229,2,0) = some P783L6229S2O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (783,5794,5,0) ∨ k = (783,5794,6,0) ∨ k = (783,5794,7,0) ∨ k = (783,5794,8,0) ∨ k = (783,5794,9,0) ∨ k = (783,5794,10,0) ∨ k = (783,5794,12,0) ∨ k = (783,5794,14,0) ∨ k = (783,5794,15,0) ∨ k = (783,6132,0,0) ∨ k = (783,6132,1,0) ∨ k = (783,6137,0,0) ∨ k = (783,6137,1,0) ∨ k = (783,6229,0,0) ∨ k = (783,6229,1,0) ∨ k = (783,6229,2,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0783.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P783L5794S5O0.box = b := Option.some.inj (sourceP783L5794S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0046.rowP783L5794S5O0 p w inside
  · subst k
    have same : P783L5794S6O0.box = b := Option.some.inj (sourceP783L5794S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0046.rowP783L5794S6O0 p w inside
  · subst k
    have same : P783L5794S7O0.box = b := Option.some.inj (sourceP783L5794S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0046.rowP783L5794S7O0 p w inside
  · subst k
    have same : P783L5794S8O0.box = b := Option.some.inj (sourceP783L5794S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0046.rowP783L5794S8O0 p w inside
  · subst k
    have same : P783L5794S9O0.box = b := Option.some.inj (sourceP783L5794S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0046.rowP783L5794S9O0 p w inside
  · subst k
    have same : P783L5794S10O0.box = b := Option.some.inj (sourceP783L5794S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0046.rowP783L5794S10O0 p w inside
  · subst k
    have same : P783L5794S12O0.box = b := Option.some.inj (sourceP783L5794S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0046.rowP783L5794S12O0 p w inside
  · subst k
    have same : P783L5794S14O0.box = b := Option.some.inj (sourceP783L5794S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0046.rowP783L5794S14O0 p w inside
  · subst k
    have same : P783L5794S15O0.box = b := Option.some.inj (sourceP783L5794S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0046.rowP783L5794S15O0 p w inside
  · subst k
    have same : P783L6132S0O0.box = b := Option.some.inj (sourceP783L6132S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0046.rowP783L6132S0O0 p w inside
  · subst k
    have same : P783L6132S1O0.box = b := Option.some.inj (sourceP783L6132S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0046.rowP783L6132S1O0 p w inside
  · subst k
    have same : P783L6137S0O0.box = b := Option.some.inj (sourceP783L6137S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0046.rowP783L6137S0O0 p w inside
  · subst k
    have same : P783L6137S1O0.box = b := Option.some.inj (sourceP783L6137S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0046.rowP783L6137S1O0 p w inside
  · subst k
    have same : P783L6229S0O0.box = b := Option.some.inj (sourceP783L6229S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0046.rowP783L6229S0O0 p w inside
  · subst k
    have same : P783L6229S1O0.box = b := Option.some.inj (sourceP783L6229S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0046.rowP783L6229S1O0 p w inside
  · subst k
    have same : P783L6229S2O0.box = b := Option.some.inj (sourceP783L6229S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0046.rowP783L6229S2O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0783Block0046
