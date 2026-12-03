import Cloud.Route.Crop.AppliedLinksPart0880Block0009
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0880Block0009
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((880,11528,3,0),P880L11528S3O0.box),((880,11555,1,0),P880L11555S1O0.box),((880,11555,3,0),P880L11555S3O0.box),((880,11555,4,0),P880L11555S4O0.box),((880,11555,5,0),P880L11555S5O0.box),((880,11555,6,0),P880L11555S6O0.box),((880,11555,7,0),P880L11555S7O0.box),((880,11555,8,0),P880L11555S8O0.box),((880,11555,9,0),P880L11555S9O0.box),((880,11555,10,0),P880L11555S10O0.box),((880,11555,11,0),P880L11555S11O0.box),((880,11555,15,0),P880L11555S15O0.box),((880,11555,16,0),P880L11555S16O0.box),((880,11555,17,0),P880L11555S17O0.box),((880,11555,18,0),P880L11555S18O0.box),((880,11555,19,0),P880L11555S19O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP880L11528S3O0 : source (880,11528,3,0) = some P880L11528S3O0.box := by decide +kernel
theorem sourceP880L11555S1O0 : source (880,11555,1,0) = some P880L11555S1O0.box := by decide +kernel
theorem sourceP880L11555S3O0 : source (880,11555,3,0) = some P880L11555S3O0.box := by decide +kernel
theorem sourceP880L11555S4O0 : source (880,11555,4,0) = some P880L11555S4O0.box := by decide +kernel
theorem sourceP880L11555S5O0 : source (880,11555,5,0) = some P880L11555S5O0.box := by decide +kernel
theorem sourceP880L11555S6O0 : source (880,11555,6,0) = some P880L11555S6O0.box := by decide +kernel
theorem sourceP880L11555S7O0 : source (880,11555,7,0) = some P880L11555S7O0.box := by decide +kernel
theorem sourceP880L11555S8O0 : source (880,11555,8,0) = some P880L11555S8O0.box := by decide +kernel
theorem sourceP880L11555S9O0 : source (880,11555,9,0) = some P880L11555S9O0.box := by decide +kernel
theorem sourceP880L11555S10O0 : source (880,11555,10,0) = some P880L11555S10O0.box := by decide +kernel
theorem sourceP880L11555S11O0 : source (880,11555,11,0) = some P880L11555S11O0.box := by decide +kernel
theorem sourceP880L11555S15O0 : source (880,11555,15,0) = some P880L11555S15O0.box := by decide +kernel
theorem sourceP880L11555S16O0 : source (880,11555,16,0) = some P880L11555S16O0.box := by decide +kernel
theorem sourceP880L11555S17O0 : source (880,11555,17,0) = some P880L11555S17O0.box := by decide +kernel
theorem sourceP880L11555S18O0 : source (880,11555,18,0) = some P880L11555S18O0.box := by decide +kernel
theorem sourceP880L11555S19O0 : source (880,11555,19,0) = some P880L11555S19O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (880,11528,3,0) ∨ k = (880,11555,1,0) ∨ k = (880,11555,3,0) ∨ k = (880,11555,4,0) ∨ k = (880,11555,5,0) ∨ k = (880,11555,6,0) ∨ k = (880,11555,7,0) ∨ k = (880,11555,8,0) ∨ k = (880,11555,9,0) ∨ k = (880,11555,10,0) ∨ k = (880,11555,11,0) ∨ k = (880,11555,15,0) ∨ k = (880,11555,16,0) ∨ k = (880,11555,17,0) ∨ k = (880,11555,18,0) ∨ k = (880,11555,19,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0880.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P880L11528S3O0.box = b := Option.some.inj (sourceP880L11528S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0009.rowP880L11528S3O0 p w inside
  · subst k
    have same : P880L11555S1O0.box = b := Option.some.inj (sourceP880L11555S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0009.rowP880L11555S1O0 p w inside
  · subst k
    have same : P880L11555S3O0.box = b := Option.some.inj (sourceP880L11555S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0009.rowP880L11555S3O0 p w inside
  · subst k
    have same : P880L11555S4O0.box = b := Option.some.inj (sourceP880L11555S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0009.rowP880L11555S4O0 p w inside
  · subst k
    have same : P880L11555S5O0.box = b := Option.some.inj (sourceP880L11555S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0009.rowP880L11555S5O0 p w inside
  · subst k
    have same : P880L11555S6O0.box = b := Option.some.inj (sourceP880L11555S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0009.rowP880L11555S6O0 p w inside
  · subst k
    have same : P880L11555S7O0.box = b := Option.some.inj (sourceP880L11555S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0009.rowP880L11555S7O0 p w inside
  · subst k
    have same : P880L11555S8O0.box = b := Option.some.inj (sourceP880L11555S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0009.rowP880L11555S8O0 p w inside
  · subst k
    have same : P880L11555S9O0.box = b := Option.some.inj (sourceP880L11555S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0009.rowP880L11555S9O0 p w inside
  · subst k
    have same : P880L11555S10O0.box = b := Option.some.inj (sourceP880L11555S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0009.rowP880L11555S10O0 p w inside
  · subst k
    have same : P880L11555S11O0.box = b := Option.some.inj (sourceP880L11555S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0009.rowP880L11555S11O0 p w inside
  · subst k
    have same : P880L11555S15O0.box = b := Option.some.inj (sourceP880L11555S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0009.rowP880L11555S15O0 p w inside
  · subst k
    have same : P880L11555S16O0.box = b := Option.some.inj (sourceP880L11555S16O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0009.rowP880L11555S16O0 p w inside
  · subst k
    have same : P880L11555S17O0.box = b := Option.some.inj (sourceP880L11555S17O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0009.rowP880L11555S17O0 p w inside
  · subst k
    have same : P880L11555S18O0.box = b := Option.some.inj (sourceP880L11555S18O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0009.rowP880L11555S18O0 p w inside
  · subst k
    have same : P880L11555S19O0.box = b := Option.some.inj (sourceP880L11555S19O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0009.rowP880L11555S19O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0880Block0009
