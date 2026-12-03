import Cloud.Route.Crop.AppliedLinksPart0783Block0052
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0783Block0052
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((783,6706,2,0),P783L6706S2O0.box),((783,6706,3,0),P783L6706S3O0.box),((783,6706,5,0),P783L6706S5O0.box),((783,6706,6,0),P783L6706S6O0.box),((783,6706,7,0),P783L6706S7O0.box),((783,6706,8,0),P783L6706S8O0.box),((783,6706,9,0),P783L6706S9O0.box),((783,6706,10,0),P783L6706S10O0.box),((783,6706,12,0),P783L6706S12O0.box),((783,6706,14,0),P783L6706S14O0.box),((783,6706,15,0),P783L6706S15O0.box),((783,6706,17,0),P783L6706S17O0.box),((783,6706,19,0),P783L6706S19O0.box),((783,6706,21,0),P783L6706S21O0.box),((783,6706,25,0),P783L6706S25O0.box),((783,6706,28,0),P783L6706S28O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP783L6706S2O0 : source (783,6706,2,0) = some P783L6706S2O0.box := by decide +kernel
theorem sourceP783L6706S3O0 : source (783,6706,3,0) = some P783L6706S3O0.box := by decide +kernel
theorem sourceP783L6706S5O0 : source (783,6706,5,0) = some P783L6706S5O0.box := by decide +kernel
theorem sourceP783L6706S6O0 : source (783,6706,6,0) = some P783L6706S6O0.box := by decide +kernel
theorem sourceP783L6706S7O0 : source (783,6706,7,0) = some P783L6706S7O0.box := by decide +kernel
theorem sourceP783L6706S8O0 : source (783,6706,8,0) = some P783L6706S8O0.box := by decide +kernel
theorem sourceP783L6706S9O0 : source (783,6706,9,0) = some P783L6706S9O0.box := by decide +kernel
theorem sourceP783L6706S10O0 : source (783,6706,10,0) = some P783L6706S10O0.box := by decide +kernel
theorem sourceP783L6706S12O0 : source (783,6706,12,0) = some P783L6706S12O0.box := by decide +kernel
theorem sourceP783L6706S14O0 : source (783,6706,14,0) = some P783L6706S14O0.box := by decide +kernel
theorem sourceP783L6706S15O0 : source (783,6706,15,0) = some P783L6706S15O0.box := by decide +kernel
theorem sourceP783L6706S17O0 : source (783,6706,17,0) = some P783L6706S17O0.box := by decide +kernel
theorem sourceP783L6706S19O0 : source (783,6706,19,0) = some P783L6706S19O0.box := by decide +kernel
theorem sourceP783L6706S21O0 : source (783,6706,21,0) = some P783L6706S21O0.box := by decide +kernel
theorem sourceP783L6706S25O0 : source (783,6706,25,0) = some P783L6706S25O0.box := by decide +kernel
theorem sourceP783L6706S28O0 : source (783,6706,28,0) = some P783L6706S28O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (783,6706,2,0) ∨ k = (783,6706,3,0) ∨ k = (783,6706,5,0) ∨ k = (783,6706,6,0) ∨ k = (783,6706,7,0) ∨ k = (783,6706,8,0) ∨ k = (783,6706,9,0) ∨ k = (783,6706,10,0) ∨ k = (783,6706,12,0) ∨ k = (783,6706,14,0) ∨ k = (783,6706,15,0) ∨ k = (783,6706,17,0) ∨ k = (783,6706,19,0) ∨ k = (783,6706,21,0) ∨ k = (783,6706,25,0) ∨ k = (783,6706,28,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0783.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P783L6706S2O0.box = b := Option.some.inj (sourceP783L6706S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0052.rowP783L6706S2O0 p w inside
  · subst k
    have same : P783L6706S3O0.box = b := Option.some.inj (sourceP783L6706S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0052.rowP783L6706S3O0 p w inside
  · subst k
    have same : P783L6706S5O0.box = b := Option.some.inj (sourceP783L6706S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0052.rowP783L6706S5O0 p w inside
  · subst k
    have same : P783L6706S6O0.box = b := Option.some.inj (sourceP783L6706S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0052.rowP783L6706S6O0 p w inside
  · subst k
    have same : P783L6706S7O0.box = b := Option.some.inj (sourceP783L6706S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0052.rowP783L6706S7O0 p w inside
  · subst k
    have same : P783L6706S8O0.box = b := Option.some.inj (sourceP783L6706S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0052.rowP783L6706S8O0 p w inside
  · subst k
    have same : P783L6706S9O0.box = b := Option.some.inj (sourceP783L6706S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0052.rowP783L6706S9O0 p w inside
  · subst k
    have same : P783L6706S10O0.box = b := Option.some.inj (sourceP783L6706S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0052.rowP783L6706S10O0 p w inside
  · subst k
    have same : P783L6706S12O0.box = b := Option.some.inj (sourceP783L6706S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0052.rowP783L6706S12O0 p w inside
  · subst k
    have same : P783L6706S14O0.box = b := Option.some.inj (sourceP783L6706S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0052.rowP783L6706S14O0 p w inside
  · subst k
    have same : P783L6706S15O0.box = b := Option.some.inj (sourceP783L6706S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0052.rowP783L6706S15O0 p w inside
  · subst k
    have same : P783L6706S17O0.box = b := Option.some.inj (sourceP783L6706S17O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0052.rowP783L6706S17O0 p w inside
  · subst k
    have same : P783L6706S19O0.box = b := Option.some.inj (sourceP783L6706S19O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0052.rowP783L6706S19O0 p w inside
  · subst k
    have same : P783L6706S21O0.box = b := Option.some.inj (sourceP783L6706S21O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0052.rowP783L6706S21O0 p w inside
  · subst k
    have same : P783L6706S25O0.box = b := Option.some.inj (sourceP783L6706S25O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0052.rowP783L6706S25O0 p w inside
  · subst k
    have same : P783L6706S28O0.box = b := Option.some.inj (sourceP783L6706S28O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0052.rowP783L6706S28O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0783Block0052
