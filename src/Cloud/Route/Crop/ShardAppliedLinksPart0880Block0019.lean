import Cloud.Route.Crop.AppliedLinksPart0880Block0019
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0880Block0019
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((880,12286,1,0),P880L12286S1O0.box),((880,12286,2,0),P880L12286S2O0.box),((880,12286,3,0),P880L12286S3O0.box),((880,12286,4,0),P880L12286S4O0.box),((880,12286,6,0),P880L12286S6O0.box),((880,12286,8,0),P880L12286S8O0.box),((880,12286,9,0),P880L12286S9O0.box),((880,12286,10,0),P880L12286S10O0.box),((880,12286,11,0),P880L12286S11O0.box),((880,12286,12,0),P880L12286S12O0.box),((880,12286,14,0),P880L12286S14O0.box),((880,12286,16,0),P880L12286S16O0.box),((880,12286,17,0),P880L12286S17O0.box),((880,12286,18,0),P880L12286S18O0.box),((880,12306,0,0),P880L12306S0O0.box),((880,12306,1,0),P880L12306S1O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP880L12286S1O0 : source (880,12286,1,0) = some P880L12286S1O0.box := by decide +kernel
theorem sourceP880L12286S2O0 : source (880,12286,2,0) = some P880L12286S2O0.box := by decide +kernel
theorem sourceP880L12286S3O0 : source (880,12286,3,0) = some P880L12286S3O0.box := by decide +kernel
theorem sourceP880L12286S4O0 : source (880,12286,4,0) = some P880L12286S4O0.box := by decide +kernel
theorem sourceP880L12286S6O0 : source (880,12286,6,0) = some P880L12286S6O0.box := by decide +kernel
theorem sourceP880L12286S8O0 : source (880,12286,8,0) = some P880L12286S8O0.box := by decide +kernel
theorem sourceP880L12286S9O0 : source (880,12286,9,0) = some P880L12286S9O0.box := by decide +kernel
theorem sourceP880L12286S10O0 : source (880,12286,10,0) = some P880L12286S10O0.box := by decide +kernel
theorem sourceP880L12286S11O0 : source (880,12286,11,0) = some P880L12286S11O0.box := by decide +kernel
theorem sourceP880L12286S12O0 : source (880,12286,12,0) = some P880L12286S12O0.box := by decide +kernel
theorem sourceP880L12286S14O0 : source (880,12286,14,0) = some P880L12286S14O0.box := by decide +kernel
theorem sourceP880L12286S16O0 : source (880,12286,16,0) = some P880L12286S16O0.box := by decide +kernel
theorem sourceP880L12286S17O0 : source (880,12286,17,0) = some P880L12286S17O0.box := by decide +kernel
theorem sourceP880L12286S18O0 : source (880,12286,18,0) = some P880L12286S18O0.box := by decide +kernel
theorem sourceP880L12306S0O0 : source (880,12306,0,0) = some P880L12306S0O0.box := by decide +kernel
theorem sourceP880L12306S1O0 : source (880,12306,1,0) = some P880L12306S1O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (880,12286,1,0) ∨ k = (880,12286,2,0) ∨ k = (880,12286,3,0) ∨ k = (880,12286,4,0) ∨ k = (880,12286,6,0) ∨ k = (880,12286,8,0) ∨ k = (880,12286,9,0) ∨ k = (880,12286,10,0) ∨ k = (880,12286,11,0) ∨ k = (880,12286,12,0) ∨ k = (880,12286,14,0) ∨ k = (880,12286,16,0) ∨ k = (880,12286,17,0) ∨ k = (880,12286,18,0) ∨ k = (880,12306,0,0) ∨ k = (880,12306,1,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0880.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P880L12286S1O0.box = b := Option.some.inj (sourceP880L12286S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0019.rowP880L12286S1O0 p w inside
  · subst k
    have same : P880L12286S2O0.box = b := Option.some.inj (sourceP880L12286S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0019.rowP880L12286S2O0 p w inside
  · subst k
    have same : P880L12286S3O0.box = b := Option.some.inj (sourceP880L12286S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0019.rowP880L12286S3O0 p w inside
  · subst k
    have same : P880L12286S4O0.box = b := Option.some.inj (sourceP880L12286S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0019.rowP880L12286S4O0 p w inside
  · subst k
    have same : P880L12286S6O0.box = b := Option.some.inj (sourceP880L12286S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0019.rowP880L12286S6O0 p w inside
  · subst k
    have same : P880L12286S8O0.box = b := Option.some.inj (sourceP880L12286S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0019.rowP880L12286S8O0 p w inside
  · subst k
    have same : P880L12286S9O0.box = b := Option.some.inj (sourceP880L12286S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0019.rowP880L12286S9O0 p w inside
  · subst k
    have same : P880L12286S10O0.box = b := Option.some.inj (sourceP880L12286S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0019.rowP880L12286S10O0 p w inside
  · subst k
    have same : P880L12286S11O0.box = b := Option.some.inj (sourceP880L12286S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0019.rowP880L12286S11O0 p w inside
  · subst k
    have same : P880L12286S12O0.box = b := Option.some.inj (sourceP880L12286S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0019.rowP880L12286S12O0 p w inside
  · subst k
    have same : P880L12286S14O0.box = b := Option.some.inj (sourceP880L12286S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0019.rowP880L12286S14O0 p w inside
  · subst k
    have same : P880L12286S16O0.box = b := Option.some.inj (sourceP880L12286S16O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0019.rowP880L12286S16O0 p w inside
  · subst k
    have same : P880L12286S17O0.box = b := Option.some.inj (sourceP880L12286S17O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0019.rowP880L12286S17O0 p w inside
  · subst k
    have same : P880L12286S18O0.box = b := Option.some.inj (sourceP880L12286S18O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0019.rowP880L12286S18O0 p w inside
  · subst k
    have same : P880L12306S0O0.box = b := Option.some.inj (sourceP880L12306S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0019.rowP880L12306S0O0 p w inside
  · subst k
    have same : P880L12306S1O0.box = b := Option.some.inj (sourceP880L12306S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0019.rowP880L12306S1O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0880Block0019
