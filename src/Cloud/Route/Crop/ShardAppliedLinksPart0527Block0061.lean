import Cloud.Route.Crop.AppliedLinksPart0527Block0061
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0527Block0061
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((527,5142,5,0),P527L5142S5O0.box),((527,5631,1,0),P527L5631S1O0.box),((527,5631,2,0),P527L5631S2O0.box),((527,5631,3,0),P527L5631S3O0.box),((527,5631,4,0),P527L5631S4O0.box),((527,5631,5,0),P527L5631S5O0.box),((527,5631,6,0),P527L5631S6O0.box),((527,5631,7,0),P527L5631S7O0.box),((527,5659,3,0),P527L5659S3O0.box),((527,5659,4,0),P527L5659S4O0.box),((527,5659,12,0),P527L5659S12O0.box),((527,5659,13,0),P527L5659S13O0.box),((527,5659,14,0),P527L5659S14O0.box),((527,5812,0,0),P527L5812S0O0.box),((527,5812,1,0),P527L5812S1O0.box),((527,5812,2,0),P527L5812S2O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP527L5142S5O0 : source (527,5142,5,0) = some P527L5142S5O0.box := by decide +kernel
theorem sourceP527L5631S1O0 : source (527,5631,1,0) = some P527L5631S1O0.box := by decide +kernel
theorem sourceP527L5631S2O0 : source (527,5631,2,0) = some P527L5631S2O0.box := by decide +kernel
theorem sourceP527L5631S3O0 : source (527,5631,3,0) = some P527L5631S3O0.box := by decide +kernel
theorem sourceP527L5631S4O0 : source (527,5631,4,0) = some P527L5631S4O0.box := by decide +kernel
theorem sourceP527L5631S5O0 : source (527,5631,5,0) = some P527L5631S5O0.box := by decide +kernel
theorem sourceP527L5631S6O0 : source (527,5631,6,0) = some P527L5631S6O0.box := by decide +kernel
theorem sourceP527L5631S7O0 : source (527,5631,7,0) = some P527L5631S7O0.box := by decide +kernel
theorem sourceP527L5659S3O0 : source (527,5659,3,0) = some P527L5659S3O0.box := by decide +kernel
theorem sourceP527L5659S4O0 : source (527,5659,4,0) = some P527L5659S4O0.box := by decide +kernel
theorem sourceP527L5659S12O0 : source (527,5659,12,0) = some P527L5659S12O0.box := by decide +kernel
theorem sourceP527L5659S13O0 : source (527,5659,13,0) = some P527L5659S13O0.box := by decide +kernel
theorem sourceP527L5659S14O0 : source (527,5659,14,0) = some P527L5659S14O0.box := by decide +kernel
theorem sourceP527L5812S0O0 : source (527,5812,0,0) = some P527L5812S0O0.box := by decide +kernel
theorem sourceP527L5812S1O0 : source (527,5812,1,0) = some P527L5812S1O0.box := by decide +kernel
theorem sourceP527L5812S2O0 : source (527,5812,2,0) = some P527L5812S2O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (527,5142,5,0) ∨ k = (527,5631,1,0) ∨ k = (527,5631,2,0) ∨ k = (527,5631,3,0) ∨ k = (527,5631,4,0) ∨ k = (527,5631,5,0) ∨ k = (527,5631,6,0) ∨ k = (527,5631,7,0) ∨ k = (527,5659,3,0) ∨ k = (527,5659,4,0) ∨ k = (527,5659,12,0) ∨ k = (527,5659,13,0) ∨ k = (527,5659,14,0) ∨ k = (527,5812,0,0) ∨ k = (527,5812,1,0) ∨ k = (527,5812,2,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0527.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P527L5142S5O0.box = b := Option.some.inj (sourceP527L5142S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0061.rowP527L5142S5O0 p w inside
  · subst k
    have same : P527L5631S1O0.box = b := Option.some.inj (sourceP527L5631S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0061.rowP527L5631S1O0 p w inside
  · subst k
    have same : P527L5631S2O0.box = b := Option.some.inj (sourceP527L5631S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0061.rowP527L5631S2O0 p w inside
  · subst k
    have same : P527L5631S3O0.box = b := Option.some.inj (sourceP527L5631S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0061.rowP527L5631S3O0 p w inside
  · subst k
    have same : P527L5631S4O0.box = b := Option.some.inj (sourceP527L5631S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0061.rowP527L5631S4O0 p w inside
  · subst k
    have same : P527L5631S5O0.box = b := Option.some.inj (sourceP527L5631S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0061.rowP527L5631S5O0 p w inside
  · subst k
    have same : P527L5631S6O0.box = b := Option.some.inj (sourceP527L5631S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0061.rowP527L5631S6O0 p w inside
  · subst k
    have same : P527L5631S7O0.box = b := Option.some.inj (sourceP527L5631S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0061.rowP527L5631S7O0 p w inside
  · subst k
    have same : P527L5659S3O0.box = b := Option.some.inj (sourceP527L5659S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0061.rowP527L5659S3O0 p w inside
  · subst k
    have same : P527L5659S4O0.box = b := Option.some.inj (sourceP527L5659S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0061.rowP527L5659S4O0 p w inside
  · subst k
    have same : P527L5659S12O0.box = b := Option.some.inj (sourceP527L5659S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0061.rowP527L5659S12O0 p w inside
  · subst k
    have same : P527L5659S13O0.box = b := Option.some.inj (sourceP527L5659S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0061.rowP527L5659S13O0 p w inside
  · subst k
    have same : P527L5659S14O0.box = b := Option.some.inj (sourceP527L5659S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0061.rowP527L5659S14O0 p w inside
  · subst k
    have same : P527L5812S0O0.box = b := Option.some.inj (sourceP527L5812S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0061.rowP527L5812S0O0 p w inside
  · subst k
    have same : P527L5812S1O0.box = b := Option.some.inj (sourceP527L5812S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0061.rowP527L5812S1O0 p w inside
  · subst k
    have same : P527L5812S2O0.box = b := Option.some.inj (sourceP527L5812S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0061.rowP527L5812S2O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0527Block0061
