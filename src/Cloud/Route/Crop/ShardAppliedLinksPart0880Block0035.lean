import Cloud.Route.Crop.AppliedLinksPart0880Block0035
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0880Block0035
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((880,20232,1,0),P880L20232S1O0.box),((880,20260,5,0),P880L20260S5O0.box),((880,20291,2,0),P880L20291S2O0.box),((880,20519,0,0),P880L20519S0O0.box),((880,20519,1,0),P880L20519S1O0.box),((880,20526,0,0),P880L20526S0O0.box),((880,20564,0,0),P880L20564S0O0.box),((880,20788,0,0),P880L20788S0O0.box),((880,20788,1,0),P880L20788S1O0.box),((880,20848,1,0),P880L20848S1O0.box),((880,20848,2,0),P880L20848S2O0.box),((880,20849,0,0),P880L20849S0O0.box),((880,20849,2,0),P880L20849S2O0.box),((880,20849,3,0),P880L20849S3O0.box),((880,20849,4,0),P880L20849S4O0.box),((880,20857,3,0),P880L20857S3O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP880L20232S1O0 : source (880,20232,1,0) = some P880L20232S1O0.box := by decide +kernel
theorem sourceP880L20260S5O0 : source (880,20260,5,0) = some P880L20260S5O0.box := by decide +kernel
theorem sourceP880L20291S2O0 : source (880,20291,2,0) = some P880L20291S2O0.box := by decide +kernel
theorem sourceP880L20519S0O0 : source (880,20519,0,0) = some P880L20519S0O0.box := by decide +kernel
theorem sourceP880L20519S1O0 : source (880,20519,1,0) = some P880L20519S1O0.box := by decide +kernel
theorem sourceP880L20526S0O0 : source (880,20526,0,0) = some P880L20526S0O0.box := by decide +kernel
theorem sourceP880L20564S0O0 : source (880,20564,0,0) = some P880L20564S0O0.box := by decide +kernel
theorem sourceP880L20788S0O0 : source (880,20788,0,0) = some P880L20788S0O0.box := by decide +kernel
theorem sourceP880L20788S1O0 : source (880,20788,1,0) = some P880L20788S1O0.box := by decide +kernel
theorem sourceP880L20848S1O0 : source (880,20848,1,0) = some P880L20848S1O0.box := by decide +kernel
theorem sourceP880L20848S2O0 : source (880,20848,2,0) = some P880L20848S2O0.box := by decide +kernel
theorem sourceP880L20849S0O0 : source (880,20849,0,0) = some P880L20849S0O0.box := by decide +kernel
theorem sourceP880L20849S2O0 : source (880,20849,2,0) = some P880L20849S2O0.box := by decide +kernel
theorem sourceP880L20849S3O0 : source (880,20849,3,0) = some P880L20849S3O0.box := by decide +kernel
theorem sourceP880L20849S4O0 : source (880,20849,4,0) = some P880L20849S4O0.box := by decide +kernel
theorem sourceP880L20857S3O0 : source (880,20857,3,0) = some P880L20857S3O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (880,20232,1,0) ∨ k = (880,20260,5,0) ∨ k = (880,20291,2,0) ∨ k = (880,20519,0,0) ∨ k = (880,20519,1,0) ∨ k = (880,20526,0,0) ∨ k = (880,20564,0,0) ∨ k = (880,20788,0,0) ∨ k = (880,20788,1,0) ∨ k = (880,20848,1,0) ∨ k = (880,20848,2,0) ∨ k = (880,20849,0,0) ∨ k = (880,20849,2,0) ∨ k = (880,20849,3,0) ∨ k = (880,20849,4,0) ∨ k = (880,20857,3,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0880.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P880L20232S1O0.box = b := Option.some.inj (sourceP880L20232S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0035.rowP880L20232S1O0 p w inside
  · subst k
    have same : P880L20260S5O0.box = b := Option.some.inj (sourceP880L20260S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0035.rowP880L20260S5O0 p w inside
  · subst k
    have same : P880L20291S2O0.box = b := Option.some.inj (sourceP880L20291S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0035.rowP880L20291S2O0 p w inside
  · subst k
    have same : P880L20519S0O0.box = b := Option.some.inj (sourceP880L20519S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0035.rowP880L20519S0O0 p w inside
  · subst k
    have same : P880L20519S1O0.box = b := Option.some.inj (sourceP880L20519S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0035.rowP880L20519S1O0 p w inside
  · subst k
    have same : P880L20526S0O0.box = b := Option.some.inj (sourceP880L20526S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0035.rowP880L20526S0O0 p w inside
  · subst k
    have same : P880L20564S0O0.box = b := Option.some.inj (sourceP880L20564S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0035.rowP880L20564S0O0 p w inside
  · subst k
    have same : P880L20788S0O0.box = b := Option.some.inj (sourceP880L20788S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0035.rowP880L20788S0O0 p w inside
  · subst k
    have same : P880L20788S1O0.box = b := Option.some.inj (sourceP880L20788S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0035.rowP880L20788S1O0 p w inside
  · subst k
    have same : P880L20848S1O0.box = b := Option.some.inj (sourceP880L20848S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0035.rowP880L20848S1O0 p w inside
  · subst k
    have same : P880L20848S2O0.box = b := Option.some.inj (sourceP880L20848S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0035.rowP880L20848S2O0 p w inside
  · subst k
    have same : P880L20849S0O0.box = b := Option.some.inj (sourceP880L20849S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0035.rowP880L20849S0O0 p w inside
  · subst k
    have same : P880L20849S2O0.box = b := Option.some.inj (sourceP880L20849S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0035.rowP880L20849S2O0 p w inside
  · subst k
    have same : P880L20849S3O0.box = b := Option.some.inj (sourceP880L20849S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0035.rowP880L20849S3O0 p w inside
  · subst k
    have same : P880L20849S4O0.box = b := Option.some.inj (sourceP880L20849S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0035.rowP880L20849S4O0 p w inside
  · subst k
    have same : P880L20857S3O0.box = b := Option.some.inj (sourceP880L20857S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0035.rowP880L20857S3O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0880Block0035
