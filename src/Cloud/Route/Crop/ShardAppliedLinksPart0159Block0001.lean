import Cloud.Route.Crop.AppliedLinksPart0159Block0001
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0159Block0001
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((159,738,1,0),P159L738S1O0.box),((159,738,2,0),P159L738S2O0.box),((159,738,5,0),P159L738S5O0.box),((159,738,6,0),P159L738S6O0.box),((159,738,7,0),P159L738S7O0.box),((159,738,8,0),P159L738S8O0.box),((159,738,9,0),P159L738S9O0.box),((159,738,10,0),P159L738S10O0.box),((159,738,12,0),P159L738S12O0.box),((159,738,14,0),P159L738S14O0.box),((159,738,15,0),P159L738S15O0.box),((159,738,17,0),P159L738S17O0.box),((159,738,19,0),P159L738S19O0.box),((159,738,20,0),P159L738S20O0.box),((159,738,21,0),P159L738S21O0.box),((159,738,22,0),P159L738S22O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP159L738S1O0 : source (159,738,1,0) = some P159L738S1O0.box := by decide +kernel
theorem sourceP159L738S2O0 : source (159,738,2,0) = some P159L738S2O0.box := by decide +kernel
theorem sourceP159L738S5O0 : source (159,738,5,0) = some P159L738S5O0.box := by decide +kernel
theorem sourceP159L738S6O0 : source (159,738,6,0) = some P159L738S6O0.box := by decide +kernel
theorem sourceP159L738S7O0 : source (159,738,7,0) = some P159L738S7O0.box := by decide +kernel
theorem sourceP159L738S8O0 : source (159,738,8,0) = some P159L738S8O0.box := by decide +kernel
theorem sourceP159L738S9O0 : source (159,738,9,0) = some P159L738S9O0.box := by decide +kernel
theorem sourceP159L738S10O0 : source (159,738,10,0) = some P159L738S10O0.box := by decide +kernel
theorem sourceP159L738S12O0 : source (159,738,12,0) = some P159L738S12O0.box := by decide +kernel
theorem sourceP159L738S14O0 : source (159,738,14,0) = some P159L738S14O0.box := by decide +kernel
theorem sourceP159L738S15O0 : source (159,738,15,0) = some P159L738S15O0.box := by decide +kernel
theorem sourceP159L738S17O0 : source (159,738,17,0) = some P159L738S17O0.box := by decide +kernel
theorem sourceP159L738S19O0 : source (159,738,19,0) = some P159L738S19O0.box := by decide +kernel
theorem sourceP159L738S20O0 : source (159,738,20,0) = some P159L738S20O0.box := by decide +kernel
theorem sourceP159L738S21O0 : source (159,738,21,0) = some P159L738S21O0.box := by decide +kernel
theorem sourceP159L738S22O0 : source (159,738,22,0) = some P159L738S22O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (159,738,1,0) ∨ k = (159,738,2,0) ∨ k = (159,738,5,0) ∨ k = (159,738,6,0) ∨ k = (159,738,7,0) ∨ k = (159,738,8,0) ∨ k = (159,738,9,0) ∨ k = (159,738,10,0) ∨ k = (159,738,12,0) ∨ k = (159,738,14,0) ∨ k = (159,738,15,0) ∨ k = (159,738,17,0) ∨ k = (159,738,19,0) ∨ k = (159,738,20,0) ∨ k = (159,738,21,0) ∨ k = (159,738,22,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0159.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P159L738S1O0.box = b := Option.some.inj (sourceP159L738S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0159Block0001.rowP159L738S1O0 p w inside
  · subst k
    have same : P159L738S2O0.box = b := Option.some.inj (sourceP159L738S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0159Block0001.rowP159L738S2O0 p w inside
  · subst k
    have same : P159L738S5O0.box = b := Option.some.inj (sourceP159L738S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0159Block0001.rowP159L738S5O0 p w inside
  · subst k
    have same : P159L738S6O0.box = b := Option.some.inj (sourceP159L738S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0159Block0001.rowP159L738S6O0 p w inside
  · subst k
    have same : P159L738S7O0.box = b := Option.some.inj (sourceP159L738S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0159Block0001.rowP159L738S7O0 p w inside
  · subst k
    have same : P159L738S8O0.box = b := Option.some.inj (sourceP159L738S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0159Block0001.rowP159L738S8O0 p w inside
  · subst k
    have same : P159L738S9O0.box = b := Option.some.inj (sourceP159L738S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0159Block0001.rowP159L738S9O0 p w inside
  · subst k
    have same : P159L738S10O0.box = b := Option.some.inj (sourceP159L738S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0159Block0001.rowP159L738S10O0 p w inside
  · subst k
    have same : P159L738S12O0.box = b := Option.some.inj (sourceP159L738S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0159Block0001.rowP159L738S12O0 p w inside
  · subst k
    have same : P159L738S14O0.box = b := Option.some.inj (sourceP159L738S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0159Block0001.rowP159L738S14O0 p w inside
  · subst k
    have same : P159L738S15O0.box = b := Option.some.inj (sourceP159L738S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0159Block0001.rowP159L738S15O0 p w inside
  · subst k
    have same : P159L738S17O0.box = b := Option.some.inj (sourceP159L738S17O0.symm.trans found)
    subst b
    exact AppliedLinksPart0159Block0001.rowP159L738S17O0 p w inside
  · subst k
    have same : P159L738S19O0.box = b := Option.some.inj (sourceP159L738S19O0.symm.trans found)
    subst b
    exact AppliedLinksPart0159Block0001.rowP159L738S19O0 p w inside
  · subst k
    have same : P159L738S20O0.box = b := Option.some.inj (sourceP159L738S20O0.symm.trans found)
    subst b
    exact AppliedLinksPart0159Block0001.rowP159L738S20O0 p w inside
  · subst k
    have same : P159L738S21O0.box = b := Option.some.inj (sourceP159L738S21O0.symm.trans found)
    subst b
    exact AppliedLinksPart0159Block0001.rowP159L738S21O0 p w inside
  · subst k
    have same : P159L738S22O0.box = b := Option.some.inj (sourceP159L738S22O0.symm.trans found)
    subst b
    exact AppliedLinksPart0159Block0001.rowP159L738S22O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0159Block0001
