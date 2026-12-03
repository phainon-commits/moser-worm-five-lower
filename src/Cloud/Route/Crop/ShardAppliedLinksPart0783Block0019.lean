import Cloud.Route.Crop.AppliedLinksPart0783Block0019
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0783Block0019
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((783,1870,15,0),P783L1870S15O0.box),((783,1870,16,0),P783L1870S16O0.box),((783,1870,17,0),P783L1870S17O0.box),((783,1870,18,0),P783L1870S18O0.box),((783,1870,19,0),P783L1870S19O0.box),((783,1870,20,0),P783L1870S20O0.box),((783,1870,21,0),P783L1870S21O0.box),((783,1870,22,0),P783L1870S22O0.box),((783,1873,0,0),P783L1873S0O0.box),((783,1873,1,0),P783L1873S1O0.box),((783,1873,2,0),P783L1873S2O0.box),((783,1873,3,0),P783L1873S3O0.box),((783,1873,4,0),P783L1873S4O0.box),((783,1873,5,0),P783L1873S5O0.box),((783,1873,6,0),P783L1873S6O0.box),((783,1873,7,0),P783L1873S7O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP783L1870S15O0 : source (783,1870,15,0) = some P783L1870S15O0.box := by decide +kernel
theorem sourceP783L1870S16O0 : source (783,1870,16,0) = some P783L1870S16O0.box := by decide +kernel
theorem sourceP783L1870S17O0 : source (783,1870,17,0) = some P783L1870S17O0.box := by decide +kernel
theorem sourceP783L1870S18O0 : source (783,1870,18,0) = some P783L1870S18O0.box := by decide +kernel
theorem sourceP783L1870S19O0 : source (783,1870,19,0) = some P783L1870S19O0.box := by decide +kernel
theorem sourceP783L1870S20O0 : source (783,1870,20,0) = some P783L1870S20O0.box := by decide +kernel
theorem sourceP783L1870S21O0 : source (783,1870,21,0) = some P783L1870S21O0.box := by decide +kernel
theorem sourceP783L1870S22O0 : source (783,1870,22,0) = some P783L1870S22O0.box := by decide +kernel
theorem sourceP783L1873S0O0 : source (783,1873,0,0) = some P783L1873S0O0.box := by decide +kernel
theorem sourceP783L1873S1O0 : source (783,1873,1,0) = some P783L1873S1O0.box := by decide +kernel
theorem sourceP783L1873S2O0 : source (783,1873,2,0) = some P783L1873S2O0.box := by decide +kernel
theorem sourceP783L1873S3O0 : source (783,1873,3,0) = some P783L1873S3O0.box := by decide +kernel
theorem sourceP783L1873S4O0 : source (783,1873,4,0) = some P783L1873S4O0.box := by decide +kernel
theorem sourceP783L1873S5O0 : source (783,1873,5,0) = some P783L1873S5O0.box := by decide +kernel
theorem sourceP783L1873S6O0 : source (783,1873,6,0) = some P783L1873S6O0.box := by decide +kernel
theorem sourceP783L1873S7O0 : source (783,1873,7,0) = some P783L1873S7O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (783,1870,15,0) ∨ k = (783,1870,16,0) ∨ k = (783,1870,17,0) ∨ k = (783,1870,18,0) ∨ k = (783,1870,19,0) ∨ k = (783,1870,20,0) ∨ k = (783,1870,21,0) ∨ k = (783,1870,22,0) ∨ k = (783,1873,0,0) ∨ k = (783,1873,1,0) ∨ k = (783,1873,2,0) ∨ k = (783,1873,3,0) ∨ k = (783,1873,4,0) ∨ k = (783,1873,5,0) ∨ k = (783,1873,6,0) ∨ k = (783,1873,7,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0783.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P783L1870S15O0.box = b := Option.some.inj (sourceP783L1870S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0019.rowP783L1870S15O0 p w inside
  · subst k
    have same : P783L1870S16O0.box = b := Option.some.inj (sourceP783L1870S16O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0019.rowP783L1870S16O0 p w inside
  · subst k
    have same : P783L1870S17O0.box = b := Option.some.inj (sourceP783L1870S17O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0019.rowP783L1870S17O0 p w inside
  · subst k
    have same : P783L1870S18O0.box = b := Option.some.inj (sourceP783L1870S18O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0019.rowP783L1870S18O0 p w inside
  · subst k
    have same : P783L1870S19O0.box = b := Option.some.inj (sourceP783L1870S19O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0019.rowP783L1870S19O0 p w inside
  · subst k
    have same : P783L1870S20O0.box = b := Option.some.inj (sourceP783L1870S20O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0019.rowP783L1870S20O0 p w inside
  · subst k
    have same : P783L1870S21O0.box = b := Option.some.inj (sourceP783L1870S21O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0019.rowP783L1870S21O0 p w inside
  · subst k
    have same : P783L1870S22O0.box = b := Option.some.inj (sourceP783L1870S22O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0019.rowP783L1870S22O0 p w inside
  · subst k
    have same : P783L1873S0O0.box = b := Option.some.inj (sourceP783L1873S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0019.rowP783L1873S0O0 p w inside
  · subst k
    have same : P783L1873S1O0.box = b := Option.some.inj (sourceP783L1873S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0019.rowP783L1873S1O0 p w inside
  · subst k
    have same : P783L1873S2O0.box = b := Option.some.inj (sourceP783L1873S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0019.rowP783L1873S2O0 p w inside
  · subst k
    have same : P783L1873S3O0.box = b := Option.some.inj (sourceP783L1873S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0019.rowP783L1873S3O0 p w inside
  · subst k
    have same : P783L1873S4O0.box = b := Option.some.inj (sourceP783L1873S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0019.rowP783L1873S4O0 p w inside
  · subst k
    have same : P783L1873S5O0.box = b := Option.some.inj (sourceP783L1873S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0019.rowP783L1873S5O0 p w inside
  · subst k
    have same : P783L1873S6O0.box = b := Option.some.inj (sourceP783L1873S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0019.rowP783L1873S6O0 p w inside
  · subst k
    have same : P783L1873S7O0.box = b := Option.some.inj (sourceP783L1873S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0019.rowP783L1873S7O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0783Block0019
