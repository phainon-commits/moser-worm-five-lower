import Cloud.Route.Crop.AppliedLinksPart0527Block0009
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0527Block0009
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((527,640,3,0),P527L640S3O0.box),((527,640,4,0),P527L640S4O0.box),((527,640,5,0),P527L640S5O0.box),((527,640,6,0),P527L640S6O0.box),((527,640,7,0),P527L640S7O0.box),((527,640,10,0),P527L640S10O0.box),((527,640,13,0),P527L640S13O0.box),((527,640,14,0),P527L640S14O0.box),((527,640,21,0),P527L640S21O0.box),((527,640,22,0),P527L640S22O0.box),((527,645,0,0),P527L645S0O0.box),((527,645,1,0),P527L645S1O0.box),((527,645,2,0),P527L645S2O0.box),((527,645,3,0),P527L645S3O0.box),((527,645,9,0),P527L645S9O0.box),((527,645,10,0),P527L645S10O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP527L640S3O0 : source (527,640,3,0) = some P527L640S3O0.box := by decide +kernel
theorem sourceP527L640S4O0 : source (527,640,4,0) = some P527L640S4O0.box := by decide +kernel
theorem sourceP527L640S5O0 : source (527,640,5,0) = some P527L640S5O0.box := by decide +kernel
theorem sourceP527L640S6O0 : source (527,640,6,0) = some P527L640S6O0.box := by decide +kernel
theorem sourceP527L640S7O0 : source (527,640,7,0) = some P527L640S7O0.box := by decide +kernel
theorem sourceP527L640S10O0 : source (527,640,10,0) = some P527L640S10O0.box := by decide +kernel
theorem sourceP527L640S13O0 : source (527,640,13,0) = some P527L640S13O0.box := by decide +kernel
theorem sourceP527L640S14O0 : source (527,640,14,0) = some P527L640S14O0.box := by decide +kernel
theorem sourceP527L640S21O0 : source (527,640,21,0) = some P527L640S21O0.box := by decide +kernel
theorem sourceP527L640S22O0 : source (527,640,22,0) = some P527L640S22O0.box := by decide +kernel
theorem sourceP527L645S0O0 : source (527,645,0,0) = some P527L645S0O0.box := by decide +kernel
theorem sourceP527L645S1O0 : source (527,645,1,0) = some P527L645S1O0.box := by decide +kernel
theorem sourceP527L645S2O0 : source (527,645,2,0) = some P527L645S2O0.box := by decide +kernel
theorem sourceP527L645S3O0 : source (527,645,3,0) = some P527L645S3O0.box := by decide +kernel
theorem sourceP527L645S9O0 : source (527,645,9,0) = some P527L645S9O0.box := by decide +kernel
theorem sourceP527L645S10O0 : source (527,645,10,0) = some P527L645S10O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (527,640,3,0) ∨ k = (527,640,4,0) ∨ k = (527,640,5,0) ∨ k = (527,640,6,0) ∨ k = (527,640,7,0) ∨ k = (527,640,10,0) ∨ k = (527,640,13,0) ∨ k = (527,640,14,0) ∨ k = (527,640,21,0) ∨ k = (527,640,22,0) ∨ k = (527,645,0,0) ∨ k = (527,645,1,0) ∨ k = (527,645,2,0) ∨ k = (527,645,3,0) ∨ k = (527,645,9,0) ∨ k = (527,645,10,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0527.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P527L640S3O0.box = b := Option.some.inj (sourceP527L640S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0009.rowP527L640S3O0 p w inside
  · subst k
    have same : P527L640S4O0.box = b := Option.some.inj (sourceP527L640S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0009.rowP527L640S4O0 p w inside
  · subst k
    have same : P527L640S5O0.box = b := Option.some.inj (sourceP527L640S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0009.rowP527L640S5O0 p w inside
  · subst k
    have same : P527L640S6O0.box = b := Option.some.inj (sourceP527L640S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0009.rowP527L640S6O0 p w inside
  · subst k
    have same : P527L640S7O0.box = b := Option.some.inj (sourceP527L640S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0009.rowP527L640S7O0 p w inside
  · subst k
    have same : P527L640S10O0.box = b := Option.some.inj (sourceP527L640S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0009.rowP527L640S10O0 p w inside
  · subst k
    have same : P527L640S13O0.box = b := Option.some.inj (sourceP527L640S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0009.rowP527L640S13O0 p w inside
  · subst k
    have same : P527L640S14O0.box = b := Option.some.inj (sourceP527L640S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0009.rowP527L640S14O0 p w inside
  · subst k
    have same : P527L640S21O0.box = b := Option.some.inj (sourceP527L640S21O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0009.rowP527L640S21O0 p w inside
  · subst k
    have same : P527L640S22O0.box = b := Option.some.inj (sourceP527L640S22O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0009.rowP527L640S22O0 p w inside
  · subst k
    have same : P527L645S0O0.box = b := Option.some.inj (sourceP527L645S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0009.rowP527L645S0O0 p w inside
  · subst k
    have same : P527L645S1O0.box = b := Option.some.inj (sourceP527L645S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0009.rowP527L645S1O0 p w inside
  · subst k
    have same : P527L645S2O0.box = b := Option.some.inj (sourceP527L645S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0009.rowP527L645S2O0 p w inside
  · subst k
    have same : P527L645S3O0.box = b := Option.some.inj (sourceP527L645S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0009.rowP527L645S3O0 p w inside
  · subst k
    have same : P527L645S9O0.box = b := Option.some.inj (sourceP527L645S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0009.rowP527L645S9O0 p w inside
  · subst k
    have same : P527L645S10O0.box = b := Option.some.inj (sourceP527L645S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0009.rowP527L645S10O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0527Block0009
