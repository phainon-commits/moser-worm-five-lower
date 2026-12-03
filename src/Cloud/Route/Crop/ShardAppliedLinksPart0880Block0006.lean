import Cloud.Route.Crop.AppliedLinksPart0880Block0006
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0880Block0006
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((880,10293,1,0),P880L10293S1O0.box),((880,10293,2,0),P880L10293S2O0.box),((880,10293,5,0),P880L10293S5O0.box),((880,10296,2,0),P880L10296S2O0.box),((880,10296,8,0),P880L10296S8O0.box),((880,10322,0,0),P880L10322S0O0.box),((880,10322,2,0),P880L10322S2O0.box),((880,10322,4,0),P880L10322S4O0.box),((880,10331,0,0),P880L10331S0O0.box),((880,10333,6,0),P880L10333S6O0.box),((880,10495,20,0),P880L10495S20O0.box),((880,10495,21,0),P880L10495S21O0.box),((880,10525,3,0),P880L10525S3O0.box),((880,10525,4,0),P880L10525S4O0.box),((880,10525,10,0),P880L10525S10O0.box),((880,10525,21,0),P880L10525S21O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP880L10293S1O0 : source (880,10293,1,0) = some P880L10293S1O0.box := by decide +kernel
theorem sourceP880L10293S2O0 : source (880,10293,2,0) = some P880L10293S2O0.box := by decide +kernel
theorem sourceP880L10293S5O0 : source (880,10293,5,0) = some P880L10293S5O0.box := by decide +kernel
theorem sourceP880L10296S2O0 : source (880,10296,2,0) = some P880L10296S2O0.box := by decide +kernel
theorem sourceP880L10296S8O0 : source (880,10296,8,0) = some P880L10296S8O0.box := by decide +kernel
theorem sourceP880L10322S0O0 : source (880,10322,0,0) = some P880L10322S0O0.box := by decide +kernel
theorem sourceP880L10322S2O0 : source (880,10322,2,0) = some P880L10322S2O0.box := by decide +kernel
theorem sourceP880L10322S4O0 : source (880,10322,4,0) = some P880L10322S4O0.box := by decide +kernel
theorem sourceP880L10331S0O0 : source (880,10331,0,0) = some P880L10331S0O0.box := by decide +kernel
theorem sourceP880L10333S6O0 : source (880,10333,6,0) = some P880L10333S6O0.box := by decide +kernel
theorem sourceP880L10495S20O0 : source (880,10495,20,0) = some P880L10495S20O0.box := by decide +kernel
theorem sourceP880L10495S21O0 : source (880,10495,21,0) = some P880L10495S21O0.box := by decide +kernel
theorem sourceP880L10525S3O0 : source (880,10525,3,0) = some P880L10525S3O0.box := by decide +kernel
theorem sourceP880L10525S4O0 : source (880,10525,4,0) = some P880L10525S4O0.box := by decide +kernel
theorem sourceP880L10525S10O0 : source (880,10525,10,0) = some P880L10525S10O0.box := by decide +kernel
theorem sourceP880L10525S21O0 : source (880,10525,21,0) = some P880L10525S21O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (880,10293,1,0) ∨ k = (880,10293,2,0) ∨ k = (880,10293,5,0) ∨ k = (880,10296,2,0) ∨ k = (880,10296,8,0) ∨ k = (880,10322,0,0) ∨ k = (880,10322,2,0) ∨ k = (880,10322,4,0) ∨ k = (880,10331,0,0) ∨ k = (880,10333,6,0) ∨ k = (880,10495,20,0) ∨ k = (880,10495,21,0) ∨ k = (880,10525,3,0) ∨ k = (880,10525,4,0) ∨ k = (880,10525,10,0) ∨ k = (880,10525,21,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0880.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P880L10293S1O0.box = b := Option.some.inj (sourceP880L10293S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0006.rowP880L10293S1O0 p w inside
  · subst k
    have same : P880L10293S2O0.box = b := Option.some.inj (sourceP880L10293S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0006.rowP880L10293S2O0 p w inside
  · subst k
    have same : P880L10293S5O0.box = b := Option.some.inj (sourceP880L10293S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0006.rowP880L10293S5O0 p w inside
  · subst k
    have same : P880L10296S2O0.box = b := Option.some.inj (sourceP880L10296S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0006.rowP880L10296S2O0 p w inside
  · subst k
    have same : P880L10296S8O0.box = b := Option.some.inj (sourceP880L10296S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0006.rowP880L10296S8O0 p w inside
  · subst k
    have same : P880L10322S0O0.box = b := Option.some.inj (sourceP880L10322S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0006.rowP880L10322S0O0 p w inside
  · subst k
    have same : P880L10322S2O0.box = b := Option.some.inj (sourceP880L10322S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0006.rowP880L10322S2O0 p w inside
  · subst k
    have same : P880L10322S4O0.box = b := Option.some.inj (sourceP880L10322S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0006.rowP880L10322S4O0 p w inside
  · subst k
    have same : P880L10331S0O0.box = b := Option.some.inj (sourceP880L10331S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0006.rowP880L10331S0O0 p w inside
  · subst k
    have same : P880L10333S6O0.box = b := Option.some.inj (sourceP880L10333S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0006.rowP880L10333S6O0 p w inside
  · subst k
    have same : P880L10495S20O0.box = b := Option.some.inj (sourceP880L10495S20O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0006.rowP880L10495S20O0 p w inside
  · subst k
    have same : P880L10495S21O0.box = b := Option.some.inj (sourceP880L10495S21O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0006.rowP880L10495S21O0 p w inside
  · subst k
    have same : P880L10525S3O0.box = b := Option.some.inj (sourceP880L10525S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0006.rowP880L10525S3O0 p w inside
  · subst k
    have same : P880L10525S4O0.box = b := Option.some.inj (sourceP880L10525S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0006.rowP880L10525S4O0 p w inside
  · subst k
    have same : P880L10525S10O0.box = b := Option.some.inj (sourceP880L10525S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0006.rowP880L10525S10O0 p w inside
  · subst k
    have same : P880L10525S21O0.box = b := Option.some.inj (sourceP880L10525S21O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0006.rowP880L10525S21O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0880Block0006
