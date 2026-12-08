import Cloud.Route.Crop.AppliedLinksPart0783Block0042
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0783Block0042
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((783,4963,2,0),P783L4963S2O0.box),((783,4963,3,0),P783L4963S3O0.box),((783,4963,4,0),P783L4963S4O0.box),((783,4963,5,0),P783L4963S5O0.box),((783,4963,6,0),P783L4963S6O0.box),((783,5029,1,0),P783L5029S1O0.box),((783,5029,2,0),P783L5029S2O0.box),((783,5029,3,0),P783L5029S3O0.box),((783,5029,4,0),P783L5029S4O0.box),((783,5029,5,0),P783L5029S5O0.box),((783,5029,6,0),P783L5029S6O0.box),((783,5029,9,0),P783L5029S9O0.box),((783,5173,0,0),P783L5173S0O0.box),((783,5173,2,0),P783L5173S2O0.box),((783,5173,3,0),P783L5173S3O0.box),((783,5174,0,0),P783L5174S0O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP783L4963S2O0 : source (783,4963,2,0) = some P783L4963S2O0.box := by decide +kernel
theorem sourceP783L4963S3O0 : source (783,4963,3,0) = some P783L4963S3O0.box := by decide +kernel
theorem sourceP783L4963S4O0 : source (783,4963,4,0) = some P783L4963S4O0.box := by decide +kernel
theorem sourceP783L4963S5O0 : source (783,4963,5,0) = some P783L4963S5O0.box := by decide +kernel
theorem sourceP783L4963S6O0 : source (783,4963,6,0) = some P783L4963S6O0.box := by decide +kernel
theorem sourceP783L5029S1O0 : source (783,5029,1,0) = some P783L5029S1O0.box := by decide +kernel
theorem sourceP783L5029S2O0 : source (783,5029,2,0) = some P783L5029S2O0.box := by decide +kernel
theorem sourceP783L5029S3O0 : source (783,5029,3,0) = some P783L5029S3O0.box := by decide +kernel
theorem sourceP783L5029S4O0 : source (783,5029,4,0) = some P783L5029S4O0.box := by decide +kernel
theorem sourceP783L5029S5O0 : source (783,5029,5,0) = some P783L5029S5O0.box := by decide +kernel
theorem sourceP783L5029S6O0 : source (783,5029,6,0) = some P783L5029S6O0.box := by decide +kernel
theorem sourceP783L5029S9O0 : source (783,5029,9,0) = some P783L5029S9O0.box := by decide +kernel
theorem sourceP783L5173S0O0 : source (783,5173,0,0) = some P783L5173S0O0.box := by decide +kernel
theorem sourceP783L5173S2O0 : source (783,5173,2,0) = some P783L5173S2O0.box := by decide +kernel
theorem sourceP783L5173S3O0 : source (783,5173,3,0) = some P783L5173S3O0.box := by decide +kernel
theorem sourceP783L5174S0O0 : source (783,5174,0,0) = some P783L5174S0O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (783,4963,2,0) ∨ k = (783,4963,3,0) ∨ k = (783,4963,4,0) ∨ k = (783,4963,5,0) ∨ k = (783,4963,6,0) ∨ k = (783,5029,1,0) ∨ k = (783,5029,2,0) ∨ k = (783,5029,3,0) ∨ k = (783,5029,4,0) ∨ k = (783,5029,5,0) ∨ k = (783,5029,6,0) ∨ k = (783,5029,9,0) ∨ k = (783,5173,0,0) ∨ k = (783,5173,2,0) ∨ k = (783,5173,3,0) ∨ k = (783,5174,0,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0783.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P783L4963S2O0.box = b := Option.some.inj (sourceP783L4963S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0042.rowP783L4963S2O0 p w inside
  · subst k
    have same : P783L4963S3O0.box = b := Option.some.inj (sourceP783L4963S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0042.rowP783L4963S3O0 p w inside
  · subst k
    have same : P783L4963S4O0.box = b := Option.some.inj (sourceP783L4963S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0042.rowP783L4963S4O0 p w inside
  · subst k
    have same : P783L4963S5O0.box = b := Option.some.inj (sourceP783L4963S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0042.rowP783L4963S5O0 p w inside
  · subst k
    have same : P783L4963S6O0.box = b := Option.some.inj (sourceP783L4963S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0042.rowP783L4963S6O0 p w inside
  · subst k
    have same : P783L5029S1O0.box = b := Option.some.inj (sourceP783L5029S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0042.rowP783L5029S1O0 p w inside
  · subst k
    have same : P783L5029S2O0.box = b := Option.some.inj (sourceP783L5029S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0042.rowP783L5029S2O0 p w inside
  · subst k
    have same : P783L5029S3O0.box = b := Option.some.inj (sourceP783L5029S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0042.rowP783L5029S3O0 p w inside
  · subst k
    have same : P783L5029S4O0.box = b := Option.some.inj (sourceP783L5029S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0042.rowP783L5029S4O0 p w inside
  · subst k
    have same : P783L5029S5O0.box = b := Option.some.inj (sourceP783L5029S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0042.rowP783L5029S5O0 p w inside
  · subst k
    have same : P783L5029S6O0.box = b := Option.some.inj (sourceP783L5029S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0042.rowP783L5029S6O0 p w inside
  · subst k
    have same : P783L5029S9O0.box = b := Option.some.inj (sourceP783L5029S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0042.rowP783L5029S9O0 p w inside
  · subst k
    have same : P783L5173S0O0.box = b := Option.some.inj (sourceP783L5173S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0042.rowP783L5173S0O0 p w inside
  · subst k
    have same : P783L5173S2O0.box = b := Option.some.inj (sourceP783L5173S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0042.rowP783L5173S2O0 p w inside
  · subst k
    have same : P783L5173S3O0.box = b := Option.some.inj (sourceP783L5173S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0042.rowP783L5173S3O0 p w inside
  · subst k
    have same : P783L5174S0O0.box = b := Option.some.inj (sourceP783L5174S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0042.rowP783L5174S0O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0783Block0042
