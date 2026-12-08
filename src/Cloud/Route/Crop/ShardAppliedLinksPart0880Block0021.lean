import Cloud.Route.Crop.AppliedLinksPart0880Block0021
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0880Block0021
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((880,12474,4,0),P880L12474S4O0.box),((880,12474,5,0),P880L12474S5O0.box),((880,12484,0,0),P880L12484S0O0.box),((880,12492,0,0),P880L12492S0O0.box),((880,12492,2,0),P880L12492S2O0.box),((880,12492,6,0),P880L12492S6O0.box),((880,12492,7,0),P880L12492S7O0.box),((880,12493,0,0),P880L12493S0O0.box),((880,12493,1,0),P880L12493S1O0.box),((880,12493,4,0),P880L12493S4O0.box),((880,12493,5,0),P880L12493S5O0.box),((880,12494,0,0),P880L12494S0O0.box),((880,12494,3,0),P880L12494S3O0.box),((880,12509,0,0),P880L12509S0O0.box),((880,12510,0,0),P880L12510S0O0.box),((880,12510,1,0),P880L12510S1O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP880L12474S4O0 : source (880,12474,4,0) = some P880L12474S4O0.box := by decide +kernel
theorem sourceP880L12474S5O0 : source (880,12474,5,0) = some P880L12474S5O0.box := by decide +kernel
theorem sourceP880L12484S0O0 : source (880,12484,0,0) = some P880L12484S0O0.box := by decide +kernel
theorem sourceP880L12492S0O0 : source (880,12492,0,0) = some P880L12492S0O0.box := by decide +kernel
theorem sourceP880L12492S2O0 : source (880,12492,2,0) = some P880L12492S2O0.box := by decide +kernel
theorem sourceP880L12492S6O0 : source (880,12492,6,0) = some P880L12492S6O0.box := by decide +kernel
theorem sourceP880L12492S7O0 : source (880,12492,7,0) = some P880L12492S7O0.box := by decide +kernel
theorem sourceP880L12493S0O0 : source (880,12493,0,0) = some P880L12493S0O0.box := by decide +kernel
theorem sourceP880L12493S1O0 : source (880,12493,1,0) = some P880L12493S1O0.box := by decide +kernel
theorem sourceP880L12493S4O0 : source (880,12493,4,0) = some P880L12493S4O0.box := by decide +kernel
theorem sourceP880L12493S5O0 : source (880,12493,5,0) = some P880L12493S5O0.box := by decide +kernel
theorem sourceP880L12494S0O0 : source (880,12494,0,0) = some P880L12494S0O0.box := by decide +kernel
theorem sourceP880L12494S3O0 : source (880,12494,3,0) = some P880L12494S3O0.box := by decide +kernel
theorem sourceP880L12509S0O0 : source (880,12509,0,0) = some P880L12509S0O0.box := by decide +kernel
theorem sourceP880L12510S0O0 : source (880,12510,0,0) = some P880L12510S0O0.box := by decide +kernel
theorem sourceP880L12510S1O0 : source (880,12510,1,0) = some P880L12510S1O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (880,12474,4,0) ∨ k = (880,12474,5,0) ∨ k = (880,12484,0,0) ∨ k = (880,12492,0,0) ∨ k = (880,12492,2,0) ∨ k = (880,12492,6,0) ∨ k = (880,12492,7,0) ∨ k = (880,12493,0,0) ∨ k = (880,12493,1,0) ∨ k = (880,12493,4,0) ∨ k = (880,12493,5,0) ∨ k = (880,12494,0,0) ∨ k = (880,12494,3,0) ∨ k = (880,12509,0,0) ∨ k = (880,12510,0,0) ∨ k = (880,12510,1,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0880.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P880L12474S4O0.box = b := Option.some.inj (sourceP880L12474S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0021.rowP880L12474S4O0 p w inside
  · subst k
    have same : P880L12474S5O0.box = b := Option.some.inj (sourceP880L12474S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0021.rowP880L12474S5O0 p w inside
  · subst k
    have same : P880L12484S0O0.box = b := Option.some.inj (sourceP880L12484S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0021.rowP880L12484S0O0 p w inside
  · subst k
    have same : P880L12492S0O0.box = b := Option.some.inj (sourceP880L12492S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0021.rowP880L12492S0O0 p w inside
  · subst k
    have same : P880L12492S2O0.box = b := Option.some.inj (sourceP880L12492S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0021.rowP880L12492S2O0 p w inside
  · subst k
    have same : P880L12492S6O0.box = b := Option.some.inj (sourceP880L12492S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0021.rowP880L12492S6O0 p w inside
  · subst k
    have same : P880L12492S7O0.box = b := Option.some.inj (sourceP880L12492S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0021.rowP880L12492S7O0 p w inside
  · subst k
    have same : P880L12493S0O0.box = b := Option.some.inj (sourceP880L12493S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0021.rowP880L12493S0O0 p w inside
  · subst k
    have same : P880L12493S1O0.box = b := Option.some.inj (sourceP880L12493S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0021.rowP880L12493S1O0 p w inside
  · subst k
    have same : P880L12493S4O0.box = b := Option.some.inj (sourceP880L12493S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0021.rowP880L12493S4O0 p w inside
  · subst k
    have same : P880L12493S5O0.box = b := Option.some.inj (sourceP880L12493S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0021.rowP880L12493S5O0 p w inside
  · subst k
    have same : P880L12494S0O0.box = b := Option.some.inj (sourceP880L12494S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0021.rowP880L12494S0O0 p w inside
  · subst k
    have same : P880L12494S3O0.box = b := Option.some.inj (sourceP880L12494S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0021.rowP880L12494S3O0 p w inside
  · subst k
    have same : P880L12509S0O0.box = b := Option.some.inj (sourceP880L12509S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0021.rowP880L12509S0O0 p w inside
  · subst k
    have same : P880L12510S0O0.box = b := Option.some.inj (sourceP880L12510S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0021.rowP880L12510S0O0 p w inside
  · subst k
    have same : P880L12510S1O0.box = b := Option.some.inj (sourceP880L12510S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0021.rowP880L12510S1O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0880Block0021
