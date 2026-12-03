import Cloud.Route.Crop.AppliedLinksPart0783Block0010
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0783Block0010
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((783,1601,1,0),P783L1601S1O0.box),((783,1601,3,0),P783L1601S3O0.box),((783,1601,10,0),P783L1601S10O0.box),((783,1626,2,0),P783L1626S2O0.box),((783,1626,6,0),P783L1626S6O0.box),((783,1626,7,0),P783L1626S7O0.box),((783,1626,8,0),P783L1626S8O0.box),((783,1626,9,0),P783L1626S9O0.box),((783,1626,15,0),P783L1626S15O0.box),((783,1626,17,0),P783L1626S17O0.box),((783,1626,18,0),P783L1626S18O0.box),((783,1626,19,0),P783L1626S19O0.box),((783,1626,20,0),P783L1626S20O0.box),((783,1626,21,0),P783L1626S21O0.box),((783,1626,22,0),P783L1626S22O0.box),((783,1630,4,0),P783L1630S4O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP783L1601S1O0 : source (783,1601,1,0) = some P783L1601S1O0.box := by decide +kernel
theorem sourceP783L1601S3O0 : source (783,1601,3,0) = some P783L1601S3O0.box := by decide +kernel
theorem sourceP783L1601S10O0 : source (783,1601,10,0) = some P783L1601S10O0.box := by decide +kernel
theorem sourceP783L1626S2O0 : source (783,1626,2,0) = some P783L1626S2O0.box := by decide +kernel
theorem sourceP783L1626S6O0 : source (783,1626,6,0) = some P783L1626S6O0.box := by decide +kernel
theorem sourceP783L1626S7O0 : source (783,1626,7,0) = some P783L1626S7O0.box := by decide +kernel
theorem sourceP783L1626S8O0 : source (783,1626,8,0) = some P783L1626S8O0.box := by decide +kernel
theorem sourceP783L1626S9O0 : source (783,1626,9,0) = some P783L1626S9O0.box := by decide +kernel
theorem sourceP783L1626S15O0 : source (783,1626,15,0) = some P783L1626S15O0.box := by decide +kernel
theorem sourceP783L1626S17O0 : source (783,1626,17,0) = some P783L1626S17O0.box := by decide +kernel
theorem sourceP783L1626S18O0 : source (783,1626,18,0) = some P783L1626S18O0.box := by decide +kernel
theorem sourceP783L1626S19O0 : source (783,1626,19,0) = some P783L1626S19O0.box := by decide +kernel
theorem sourceP783L1626S20O0 : source (783,1626,20,0) = some P783L1626S20O0.box := by decide +kernel
theorem sourceP783L1626S21O0 : source (783,1626,21,0) = some P783L1626S21O0.box := by decide +kernel
theorem sourceP783L1626S22O0 : source (783,1626,22,0) = some P783L1626S22O0.box := by decide +kernel
theorem sourceP783L1630S4O0 : source (783,1630,4,0) = some P783L1630S4O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (783,1601,1,0) ∨ k = (783,1601,3,0) ∨ k = (783,1601,10,0) ∨ k = (783,1626,2,0) ∨ k = (783,1626,6,0) ∨ k = (783,1626,7,0) ∨ k = (783,1626,8,0) ∨ k = (783,1626,9,0) ∨ k = (783,1626,15,0) ∨ k = (783,1626,17,0) ∨ k = (783,1626,18,0) ∨ k = (783,1626,19,0) ∨ k = (783,1626,20,0) ∨ k = (783,1626,21,0) ∨ k = (783,1626,22,0) ∨ k = (783,1630,4,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0783.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P783L1601S1O0.box = b := Option.some.inj (sourceP783L1601S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0010.rowP783L1601S1O0 p w inside
  · subst k
    have same : P783L1601S3O0.box = b := Option.some.inj (sourceP783L1601S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0010.rowP783L1601S3O0 p w inside
  · subst k
    have same : P783L1601S10O0.box = b := Option.some.inj (sourceP783L1601S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0010.rowP783L1601S10O0 p w inside
  · subst k
    have same : P783L1626S2O0.box = b := Option.some.inj (sourceP783L1626S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0010.rowP783L1626S2O0 p w inside
  · subst k
    have same : P783L1626S6O0.box = b := Option.some.inj (sourceP783L1626S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0010.rowP783L1626S6O0 p w inside
  · subst k
    have same : P783L1626S7O0.box = b := Option.some.inj (sourceP783L1626S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0010.rowP783L1626S7O0 p w inside
  · subst k
    have same : P783L1626S8O0.box = b := Option.some.inj (sourceP783L1626S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0010.rowP783L1626S8O0 p w inside
  · subst k
    have same : P783L1626S9O0.box = b := Option.some.inj (sourceP783L1626S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0010.rowP783L1626S9O0 p w inside
  · subst k
    have same : P783L1626S15O0.box = b := Option.some.inj (sourceP783L1626S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0010.rowP783L1626S15O0 p w inside
  · subst k
    have same : P783L1626S17O0.box = b := Option.some.inj (sourceP783L1626S17O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0010.rowP783L1626S17O0 p w inside
  · subst k
    have same : P783L1626S18O0.box = b := Option.some.inj (sourceP783L1626S18O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0010.rowP783L1626S18O0 p w inside
  · subst k
    have same : P783L1626S19O0.box = b := Option.some.inj (sourceP783L1626S19O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0010.rowP783L1626S19O0 p w inside
  · subst k
    have same : P783L1626S20O0.box = b := Option.some.inj (sourceP783L1626S20O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0010.rowP783L1626S20O0 p w inside
  · subst k
    have same : P783L1626S21O0.box = b := Option.some.inj (sourceP783L1626S21O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0010.rowP783L1626S21O0 p w inside
  · subst k
    have same : P783L1626S22O0.box = b := Option.some.inj (sourceP783L1626S22O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0010.rowP783L1626S22O0 p w inside
  · subst k
    have same : P783L1630S4O0.box = b := Option.some.inj (sourceP783L1630S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0010.rowP783L1630S4O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0783Block0010
