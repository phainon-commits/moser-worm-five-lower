import Cloud.Route.Crop.AppliedLinksPart0880Block0010
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0880Block0010
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((880,11555,20,0),P880L11555S20O0.box),((880,11555,21,0),P880L11555S21O0.box),((880,11555,22,0),P880L11555S22O0.box),((880,11558,1,0),P880L11558S1O0.box),((880,11558,2,0),P880L11558S2O0.box),((880,11558,3,0),P880L11558S3O0.box),((880,11558,4,0),P880L11558S4O0.box),((880,11568,4,0),P880L11568S4O0.box),((880,11568,5,0),P880L11568S5O0.box),((880,11568,6,0),P880L11568S6O0.box),((880,11568,7,0),P880L11568S7O0.box),((880,11568,15,0),P880L11568S15O0.box),((880,11568,16,0),P880L11568S16O0.box),((880,11568,17,0),P880L11568S17O0.box),((880,11568,23,0),P880L11568S23O0.box),((880,11568,24,0),P880L11568S24O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP880L11555S20O0 : source (880,11555,20,0) = some P880L11555S20O0.box := by decide +kernel
theorem sourceP880L11555S21O0 : source (880,11555,21,0) = some P880L11555S21O0.box := by decide +kernel
theorem sourceP880L11555S22O0 : source (880,11555,22,0) = some P880L11555S22O0.box := by decide +kernel
theorem sourceP880L11558S1O0 : source (880,11558,1,0) = some P880L11558S1O0.box := by decide +kernel
theorem sourceP880L11558S2O0 : source (880,11558,2,0) = some P880L11558S2O0.box := by decide +kernel
theorem sourceP880L11558S3O0 : source (880,11558,3,0) = some P880L11558S3O0.box := by decide +kernel
theorem sourceP880L11558S4O0 : source (880,11558,4,0) = some P880L11558S4O0.box := by decide +kernel
theorem sourceP880L11568S4O0 : source (880,11568,4,0) = some P880L11568S4O0.box := by decide +kernel
theorem sourceP880L11568S5O0 : source (880,11568,5,0) = some P880L11568S5O0.box := by decide +kernel
theorem sourceP880L11568S6O0 : source (880,11568,6,0) = some P880L11568S6O0.box := by decide +kernel
theorem sourceP880L11568S7O0 : source (880,11568,7,0) = some P880L11568S7O0.box := by decide +kernel
theorem sourceP880L11568S15O0 : source (880,11568,15,0) = some P880L11568S15O0.box := by decide +kernel
theorem sourceP880L11568S16O0 : source (880,11568,16,0) = some P880L11568S16O0.box := by decide +kernel
theorem sourceP880L11568S17O0 : source (880,11568,17,0) = some P880L11568S17O0.box := by decide +kernel
theorem sourceP880L11568S23O0 : source (880,11568,23,0) = some P880L11568S23O0.box := by decide +kernel
theorem sourceP880L11568S24O0 : source (880,11568,24,0) = some P880L11568S24O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (880,11555,20,0) ∨ k = (880,11555,21,0) ∨ k = (880,11555,22,0) ∨ k = (880,11558,1,0) ∨ k = (880,11558,2,0) ∨ k = (880,11558,3,0) ∨ k = (880,11558,4,0) ∨ k = (880,11568,4,0) ∨ k = (880,11568,5,0) ∨ k = (880,11568,6,0) ∨ k = (880,11568,7,0) ∨ k = (880,11568,15,0) ∨ k = (880,11568,16,0) ∨ k = (880,11568,17,0) ∨ k = (880,11568,23,0) ∨ k = (880,11568,24,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0880.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P880L11555S20O0.box = b := Option.some.inj (sourceP880L11555S20O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0010.rowP880L11555S20O0 p w inside
  · subst k
    have same : P880L11555S21O0.box = b := Option.some.inj (sourceP880L11555S21O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0010.rowP880L11555S21O0 p w inside
  · subst k
    have same : P880L11555S22O0.box = b := Option.some.inj (sourceP880L11555S22O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0010.rowP880L11555S22O0 p w inside
  · subst k
    have same : P880L11558S1O0.box = b := Option.some.inj (sourceP880L11558S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0010.rowP880L11558S1O0 p w inside
  · subst k
    have same : P880L11558S2O0.box = b := Option.some.inj (sourceP880L11558S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0010.rowP880L11558S2O0 p w inside
  · subst k
    have same : P880L11558S3O0.box = b := Option.some.inj (sourceP880L11558S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0010.rowP880L11558S3O0 p w inside
  · subst k
    have same : P880L11558S4O0.box = b := Option.some.inj (sourceP880L11558S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0010.rowP880L11558S4O0 p w inside
  · subst k
    have same : P880L11568S4O0.box = b := Option.some.inj (sourceP880L11568S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0010.rowP880L11568S4O0 p w inside
  · subst k
    have same : P880L11568S5O0.box = b := Option.some.inj (sourceP880L11568S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0010.rowP880L11568S5O0 p w inside
  · subst k
    have same : P880L11568S6O0.box = b := Option.some.inj (sourceP880L11568S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0010.rowP880L11568S6O0 p w inside
  · subst k
    have same : P880L11568S7O0.box = b := Option.some.inj (sourceP880L11568S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0010.rowP880L11568S7O0 p w inside
  · subst k
    have same : P880L11568S15O0.box = b := Option.some.inj (sourceP880L11568S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0010.rowP880L11568S15O0 p w inside
  · subst k
    have same : P880L11568S16O0.box = b := Option.some.inj (sourceP880L11568S16O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0010.rowP880L11568S16O0 p w inside
  · subst k
    have same : P880L11568S17O0.box = b := Option.some.inj (sourceP880L11568S17O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0010.rowP880L11568S17O0 p w inside
  · subst k
    have same : P880L11568S23O0.box = b := Option.some.inj (sourceP880L11568S23O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0010.rowP880L11568S23O0 p w inside
  · subst k
    have same : P880L11568S24O0.box = b := Option.some.inj (sourceP880L11568S24O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0010.rowP880L11568S24O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0880Block0010
