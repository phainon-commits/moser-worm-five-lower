import Cloud.Route.Crop.AppliedLinksPart0880Block0039
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0880Block0039
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((880,22439,2,0),P880L22439S2O0.box),((880,22509,0,0),P880L22509S0O0.box),((880,22509,1,0),P880L22509S1O0.box),((880,22509,2,0),P880L22509S2O0.box),((880,22509,3,0),P880L22509S3O0.box),((880,22509,4,0),P880L22509S4O0.box),((880,22509,5,0),P880L22509S5O0.box),((880,22509,6,0),P880L22509S6O0.box),((880,22514,1,0),P880L22514S1O0.box),((880,22514,2,0),P880L22514S2O0.box),((880,22514,3,0),P880L22514S3O0.box),((880,22514,4,0),P880L22514S4O0.box),((880,22514,5,0),P880L22514S5O0.box),((880,22804,4,0),P880L22804S4O0.box),((880,22872,0,0),P880L22872S0O0.box),((880,22872,1,0),P880L22872S1O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP880L22439S2O0 : source (880,22439,2,0) = some P880L22439S2O0.box := by decide +kernel
theorem sourceP880L22509S0O0 : source (880,22509,0,0) = some P880L22509S0O0.box := by decide +kernel
theorem sourceP880L22509S1O0 : source (880,22509,1,0) = some P880L22509S1O0.box := by decide +kernel
theorem sourceP880L22509S2O0 : source (880,22509,2,0) = some P880L22509S2O0.box := by decide +kernel
theorem sourceP880L22509S3O0 : source (880,22509,3,0) = some P880L22509S3O0.box := by decide +kernel
theorem sourceP880L22509S4O0 : source (880,22509,4,0) = some P880L22509S4O0.box := by decide +kernel
theorem sourceP880L22509S5O0 : source (880,22509,5,0) = some P880L22509S5O0.box := by decide +kernel
theorem sourceP880L22509S6O0 : source (880,22509,6,0) = some P880L22509S6O0.box := by decide +kernel
theorem sourceP880L22514S1O0 : source (880,22514,1,0) = some P880L22514S1O0.box := by decide +kernel
theorem sourceP880L22514S2O0 : source (880,22514,2,0) = some P880L22514S2O0.box := by decide +kernel
theorem sourceP880L22514S3O0 : source (880,22514,3,0) = some P880L22514S3O0.box := by decide +kernel
theorem sourceP880L22514S4O0 : source (880,22514,4,0) = some P880L22514S4O0.box := by decide +kernel
theorem sourceP880L22514S5O0 : source (880,22514,5,0) = some P880L22514S5O0.box := by decide +kernel
theorem sourceP880L22804S4O0 : source (880,22804,4,0) = some P880L22804S4O0.box := by decide +kernel
theorem sourceP880L22872S0O0 : source (880,22872,0,0) = some P880L22872S0O0.box := by decide +kernel
theorem sourceP880L22872S1O0 : source (880,22872,1,0) = some P880L22872S1O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (880,22439,2,0) ∨ k = (880,22509,0,0) ∨ k = (880,22509,1,0) ∨ k = (880,22509,2,0) ∨ k = (880,22509,3,0) ∨ k = (880,22509,4,0) ∨ k = (880,22509,5,0) ∨ k = (880,22509,6,0) ∨ k = (880,22514,1,0) ∨ k = (880,22514,2,0) ∨ k = (880,22514,3,0) ∨ k = (880,22514,4,0) ∨ k = (880,22514,5,0) ∨ k = (880,22804,4,0) ∨ k = (880,22872,0,0) ∨ k = (880,22872,1,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0880.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P880L22439S2O0.box = b := Option.some.inj (sourceP880L22439S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0039.rowP880L22439S2O0 p w inside
  · subst k
    have same : P880L22509S0O0.box = b := Option.some.inj (sourceP880L22509S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0039.rowP880L22509S0O0 p w inside
  · subst k
    have same : P880L22509S1O0.box = b := Option.some.inj (sourceP880L22509S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0039.rowP880L22509S1O0 p w inside
  · subst k
    have same : P880L22509S2O0.box = b := Option.some.inj (sourceP880L22509S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0039.rowP880L22509S2O0 p w inside
  · subst k
    have same : P880L22509S3O0.box = b := Option.some.inj (sourceP880L22509S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0039.rowP880L22509S3O0 p w inside
  · subst k
    have same : P880L22509S4O0.box = b := Option.some.inj (sourceP880L22509S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0039.rowP880L22509S4O0 p w inside
  · subst k
    have same : P880L22509S5O0.box = b := Option.some.inj (sourceP880L22509S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0039.rowP880L22509S5O0 p w inside
  · subst k
    have same : P880L22509S6O0.box = b := Option.some.inj (sourceP880L22509S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0039.rowP880L22509S6O0 p w inside
  · subst k
    have same : P880L22514S1O0.box = b := Option.some.inj (sourceP880L22514S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0039.rowP880L22514S1O0 p w inside
  · subst k
    have same : P880L22514S2O0.box = b := Option.some.inj (sourceP880L22514S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0039.rowP880L22514S2O0 p w inside
  · subst k
    have same : P880L22514S3O0.box = b := Option.some.inj (sourceP880L22514S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0039.rowP880L22514S3O0 p w inside
  · subst k
    have same : P880L22514S4O0.box = b := Option.some.inj (sourceP880L22514S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0039.rowP880L22514S4O0 p w inside
  · subst k
    have same : P880L22514S5O0.box = b := Option.some.inj (sourceP880L22514S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0039.rowP880L22514S5O0 p w inside
  · subst k
    have same : P880L22804S4O0.box = b := Option.some.inj (sourceP880L22804S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0039.rowP880L22804S4O0 p w inside
  · subst k
    have same : P880L22872S0O0.box = b := Option.some.inj (sourceP880L22872S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0039.rowP880L22872S0O0 p w inside
  · subst k
    have same : P880L22872S1O0.box = b := Option.some.inj (sourceP880L22872S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0039.rowP880L22872S1O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0880Block0039
