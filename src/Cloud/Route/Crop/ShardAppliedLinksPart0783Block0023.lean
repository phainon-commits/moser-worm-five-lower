import Cloud.Route.Crop.AppliedLinksPart0783Block0023
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0783Block0023
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((783,2043,4,0),P783L2043S4O0.box),((783,2043,5,0),P783L2043S5O0.box),((783,2043,6,0),P783L2043S6O0.box),((783,2043,7,0),P783L2043S7O0.box),((783,2043,8,0),P783L2043S8O0.box),((783,2043,9,0),P783L2043S9O0.box),((783,2043,10,0),P783L2043S10O0.box),((783,2043,11,0),P783L2043S11O0.box),((783,2043,12,0),P783L2043S12O0.box),((783,2043,13,0),P783L2043S13O0.box),((783,2043,14,0),P783L2043S14O0.box),((783,2043,15,0),P783L2043S15O0.box),((783,2053,1,0),P783L2053S1O0.box),((783,2053,3,0),P783L2053S3O0.box),((783,2053,4,0),P783L2053S4O0.box),((783,2053,5,0),P783L2053S5O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP783L2043S4O0 : source (783,2043,4,0) = some P783L2043S4O0.box := by decide +kernel
theorem sourceP783L2043S5O0 : source (783,2043,5,0) = some P783L2043S5O0.box := by decide +kernel
theorem sourceP783L2043S6O0 : source (783,2043,6,0) = some P783L2043S6O0.box := by decide +kernel
theorem sourceP783L2043S7O0 : source (783,2043,7,0) = some P783L2043S7O0.box := by decide +kernel
theorem sourceP783L2043S8O0 : source (783,2043,8,0) = some P783L2043S8O0.box := by decide +kernel
theorem sourceP783L2043S9O0 : source (783,2043,9,0) = some P783L2043S9O0.box := by decide +kernel
theorem sourceP783L2043S10O0 : source (783,2043,10,0) = some P783L2043S10O0.box := by decide +kernel
theorem sourceP783L2043S11O0 : source (783,2043,11,0) = some P783L2043S11O0.box := by decide +kernel
theorem sourceP783L2043S12O0 : source (783,2043,12,0) = some P783L2043S12O0.box := by decide +kernel
theorem sourceP783L2043S13O0 : source (783,2043,13,0) = some P783L2043S13O0.box := by decide +kernel
theorem sourceP783L2043S14O0 : source (783,2043,14,0) = some P783L2043S14O0.box := by decide +kernel
theorem sourceP783L2043S15O0 : source (783,2043,15,0) = some P783L2043S15O0.box := by decide +kernel
theorem sourceP783L2053S1O0 : source (783,2053,1,0) = some P783L2053S1O0.box := by decide +kernel
theorem sourceP783L2053S3O0 : source (783,2053,3,0) = some P783L2053S3O0.box := by decide +kernel
theorem sourceP783L2053S4O0 : source (783,2053,4,0) = some P783L2053S4O0.box := by decide +kernel
theorem sourceP783L2053S5O0 : source (783,2053,5,0) = some P783L2053S5O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (783,2043,4,0) ∨ k = (783,2043,5,0) ∨ k = (783,2043,6,0) ∨ k = (783,2043,7,0) ∨ k = (783,2043,8,0) ∨ k = (783,2043,9,0) ∨ k = (783,2043,10,0) ∨ k = (783,2043,11,0) ∨ k = (783,2043,12,0) ∨ k = (783,2043,13,0) ∨ k = (783,2043,14,0) ∨ k = (783,2043,15,0) ∨ k = (783,2053,1,0) ∨ k = (783,2053,3,0) ∨ k = (783,2053,4,0) ∨ k = (783,2053,5,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0783.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P783L2043S4O0.box = b := Option.some.inj (sourceP783L2043S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0023.rowP783L2043S4O0 p w inside
  · subst k
    have same : P783L2043S5O0.box = b := Option.some.inj (sourceP783L2043S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0023.rowP783L2043S5O0 p w inside
  · subst k
    have same : P783L2043S6O0.box = b := Option.some.inj (sourceP783L2043S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0023.rowP783L2043S6O0 p w inside
  · subst k
    have same : P783L2043S7O0.box = b := Option.some.inj (sourceP783L2043S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0023.rowP783L2043S7O0 p w inside
  · subst k
    have same : P783L2043S8O0.box = b := Option.some.inj (sourceP783L2043S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0023.rowP783L2043S8O0 p w inside
  · subst k
    have same : P783L2043S9O0.box = b := Option.some.inj (sourceP783L2043S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0023.rowP783L2043S9O0 p w inside
  · subst k
    have same : P783L2043S10O0.box = b := Option.some.inj (sourceP783L2043S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0023.rowP783L2043S10O0 p w inside
  · subst k
    have same : P783L2043S11O0.box = b := Option.some.inj (sourceP783L2043S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0023.rowP783L2043S11O0 p w inside
  · subst k
    have same : P783L2043S12O0.box = b := Option.some.inj (sourceP783L2043S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0023.rowP783L2043S12O0 p w inside
  · subst k
    have same : P783L2043S13O0.box = b := Option.some.inj (sourceP783L2043S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0023.rowP783L2043S13O0 p w inside
  · subst k
    have same : P783L2043S14O0.box = b := Option.some.inj (sourceP783L2043S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0023.rowP783L2043S14O0 p w inside
  · subst k
    have same : P783L2043S15O0.box = b := Option.some.inj (sourceP783L2043S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0023.rowP783L2043S15O0 p w inside
  · subst k
    have same : P783L2053S1O0.box = b := Option.some.inj (sourceP783L2053S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0023.rowP783L2053S1O0 p w inside
  · subst k
    have same : P783L2053S3O0.box = b := Option.some.inj (sourceP783L2053S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0023.rowP783L2053S3O0 p w inside
  · subst k
    have same : P783L2053S4O0.box = b := Option.some.inj (sourceP783L2053S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0023.rowP783L2053S4O0 p w inside
  · subst k
    have same : P783L2053S5O0.box = b := Option.some.inj (sourceP783L2053S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0023.rowP783L2053S5O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0783Block0023
