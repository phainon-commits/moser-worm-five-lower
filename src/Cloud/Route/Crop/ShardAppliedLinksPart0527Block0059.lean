import Cloud.Route.Crop.AppliedLinksPart0527Block0059
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0527Block0059
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((527,5037,10,0),P527L5037S10O0.box),((527,5042,0,0),P527L5042S0O0.box),((527,5042,2,0),P527L5042S2O0.box),((527,5042,3,0),P527L5042S3O0.box),((527,5042,4,0),P527L5042S4O0.box),((527,5042,5,0),P527L5042S5O0.box),((527,5042,6,0),P527L5042S6O0.box),((527,5043,0,0),P527L5043S0O0.box),((527,5043,1,0),P527L5043S1O0.box),((527,5043,2,0),P527L5043S2O0.box),((527,5043,6,0),P527L5043S6O0.box),((527,5043,7,0),P527L5043S7O0.box),((527,5043,8,0),P527L5043S8O0.box),((527,5043,12,0),P527L5043S12O0.box),((527,5043,13,0),P527L5043S13O0.box),((527,5043,14,0),P527L5043S14O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP527L5037S10O0 : source (527,5037,10,0) = some P527L5037S10O0.box := by decide +kernel
theorem sourceP527L5042S0O0 : source (527,5042,0,0) = some P527L5042S0O0.box := by decide +kernel
theorem sourceP527L5042S2O0 : source (527,5042,2,0) = some P527L5042S2O0.box := by decide +kernel
theorem sourceP527L5042S3O0 : source (527,5042,3,0) = some P527L5042S3O0.box := by decide +kernel
theorem sourceP527L5042S4O0 : source (527,5042,4,0) = some P527L5042S4O0.box := by decide +kernel
theorem sourceP527L5042S5O0 : source (527,5042,5,0) = some P527L5042S5O0.box := by decide +kernel
theorem sourceP527L5042S6O0 : source (527,5042,6,0) = some P527L5042S6O0.box := by decide +kernel
theorem sourceP527L5043S0O0 : source (527,5043,0,0) = some P527L5043S0O0.box := by decide +kernel
theorem sourceP527L5043S1O0 : source (527,5043,1,0) = some P527L5043S1O0.box := by decide +kernel
theorem sourceP527L5043S2O0 : source (527,5043,2,0) = some P527L5043S2O0.box := by decide +kernel
theorem sourceP527L5043S6O0 : source (527,5043,6,0) = some P527L5043S6O0.box := by decide +kernel
theorem sourceP527L5043S7O0 : source (527,5043,7,0) = some P527L5043S7O0.box := by decide +kernel
theorem sourceP527L5043S8O0 : source (527,5043,8,0) = some P527L5043S8O0.box := by decide +kernel
theorem sourceP527L5043S12O0 : source (527,5043,12,0) = some P527L5043S12O0.box := by decide +kernel
theorem sourceP527L5043S13O0 : source (527,5043,13,0) = some P527L5043S13O0.box := by decide +kernel
theorem sourceP527L5043S14O0 : source (527,5043,14,0) = some P527L5043S14O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (527,5037,10,0) ∨ k = (527,5042,0,0) ∨ k = (527,5042,2,0) ∨ k = (527,5042,3,0) ∨ k = (527,5042,4,0) ∨ k = (527,5042,5,0) ∨ k = (527,5042,6,0) ∨ k = (527,5043,0,0) ∨ k = (527,5043,1,0) ∨ k = (527,5043,2,0) ∨ k = (527,5043,6,0) ∨ k = (527,5043,7,0) ∨ k = (527,5043,8,0) ∨ k = (527,5043,12,0) ∨ k = (527,5043,13,0) ∨ k = (527,5043,14,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0527.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P527L5037S10O0.box = b := Option.some.inj (sourceP527L5037S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0059.rowP527L5037S10O0 p w inside
  · subst k
    have same : P527L5042S0O0.box = b := Option.some.inj (sourceP527L5042S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0059.rowP527L5042S0O0 p w inside
  · subst k
    have same : P527L5042S2O0.box = b := Option.some.inj (sourceP527L5042S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0059.rowP527L5042S2O0 p w inside
  · subst k
    have same : P527L5042S3O0.box = b := Option.some.inj (sourceP527L5042S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0059.rowP527L5042S3O0 p w inside
  · subst k
    have same : P527L5042S4O0.box = b := Option.some.inj (sourceP527L5042S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0059.rowP527L5042S4O0 p w inside
  · subst k
    have same : P527L5042S5O0.box = b := Option.some.inj (sourceP527L5042S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0059.rowP527L5042S5O0 p w inside
  · subst k
    have same : P527L5042S6O0.box = b := Option.some.inj (sourceP527L5042S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0059.rowP527L5042S6O0 p w inside
  · subst k
    have same : P527L5043S0O0.box = b := Option.some.inj (sourceP527L5043S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0059.rowP527L5043S0O0 p w inside
  · subst k
    have same : P527L5043S1O0.box = b := Option.some.inj (sourceP527L5043S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0059.rowP527L5043S1O0 p w inside
  · subst k
    have same : P527L5043S2O0.box = b := Option.some.inj (sourceP527L5043S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0059.rowP527L5043S2O0 p w inside
  · subst k
    have same : P527L5043S6O0.box = b := Option.some.inj (sourceP527L5043S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0059.rowP527L5043S6O0 p w inside
  · subst k
    have same : P527L5043S7O0.box = b := Option.some.inj (sourceP527L5043S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0059.rowP527L5043S7O0 p w inside
  · subst k
    have same : P527L5043S8O0.box = b := Option.some.inj (sourceP527L5043S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0059.rowP527L5043S8O0 p w inside
  · subst k
    have same : P527L5043S12O0.box = b := Option.some.inj (sourceP527L5043S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0059.rowP527L5043S12O0 p w inside
  · subst k
    have same : P527L5043S13O0.box = b := Option.some.inj (sourceP527L5043S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0059.rowP527L5043S13O0 p w inside
  · subst k
    have same : P527L5043S14O0.box = b := Option.some.inj (sourceP527L5043S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0059.rowP527L5043S14O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0527Block0059
