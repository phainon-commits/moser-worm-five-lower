import Cloud.Route.Crop.AppliedLinksPart0880Block0020
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0880Block0020
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((880,12327,0,0),P880L12327S0O0.box),((880,12327,1,0),P880L12327S1O0.box),((880,12380,0,0),P880L12380S0O0.box),((880,12382,1,0),P880L12382S1O0.box),((880,12382,2,0),P880L12382S2O0.box),((880,12382,3,0),P880L12382S3O0.box),((880,12382,4,0),P880L12382S4O0.box),((880,12382,7,0),P880L12382S7O0.box),((880,12382,8,0),P880L12382S8O0.box),((880,12382,11,0),P880L12382S11O0.box),((880,12382,12,0),P880L12382S12O0.box),((880,12382,13,0),P880L12382S13O0.box),((880,12382,14,0),P880L12382S14O0.box),((880,12382,15,0),P880L12382S15O0.box),((880,12407,3,0),P880L12407S3O0.box),((880,12455,0,0),P880L12455S0O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP880L12327S0O0 : source (880,12327,0,0) = some P880L12327S0O0.box := by decide +kernel
theorem sourceP880L12327S1O0 : source (880,12327,1,0) = some P880L12327S1O0.box := by decide +kernel
theorem sourceP880L12380S0O0 : source (880,12380,0,0) = some P880L12380S0O0.box := by decide +kernel
theorem sourceP880L12382S1O0 : source (880,12382,1,0) = some P880L12382S1O0.box := by decide +kernel
theorem sourceP880L12382S2O0 : source (880,12382,2,0) = some P880L12382S2O0.box := by decide +kernel
theorem sourceP880L12382S3O0 : source (880,12382,3,0) = some P880L12382S3O0.box := by decide +kernel
theorem sourceP880L12382S4O0 : source (880,12382,4,0) = some P880L12382S4O0.box := by decide +kernel
theorem sourceP880L12382S7O0 : source (880,12382,7,0) = some P880L12382S7O0.box := by decide +kernel
theorem sourceP880L12382S8O0 : source (880,12382,8,0) = some P880L12382S8O0.box := by decide +kernel
theorem sourceP880L12382S11O0 : source (880,12382,11,0) = some P880L12382S11O0.box := by decide +kernel
theorem sourceP880L12382S12O0 : source (880,12382,12,0) = some P880L12382S12O0.box := by decide +kernel
theorem sourceP880L12382S13O0 : source (880,12382,13,0) = some P880L12382S13O0.box := by decide +kernel
theorem sourceP880L12382S14O0 : source (880,12382,14,0) = some P880L12382S14O0.box := by decide +kernel
theorem sourceP880L12382S15O0 : source (880,12382,15,0) = some P880L12382S15O0.box := by decide +kernel
theorem sourceP880L12407S3O0 : source (880,12407,3,0) = some P880L12407S3O0.box := by decide +kernel
theorem sourceP880L12455S0O0 : source (880,12455,0,0) = some P880L12455S0O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (880,12327,0,0) ∨ k = (880,12327,1,0) ∨ k = (880,12380,0,0) ∨ k = (880,12382,1,0) ∨ k = (880,12382,2,0) ∨ k = (880,12382,3,0) ∨ k = (880,12382,4,0) ∨ k = (880,12382,7,0) ∨ k = (880,12382,8,0) ∨ k = (880,12382,11,0) ∨ k = (880,12382,12,0) ∨ k = (880,12382,13,0) ∨ k = (880,12382,14,0) ∨ k = (880,12382,15,0) ∨ k = (880,12407,3,0) ∨ k = (880,12455,0,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0880.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P880L12327S0O0.box = b := Option.some.inj (sourceP880L12327S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0020.rowP880L12327S0O0 p w inside
  · subst k
    have same : P880L12327S1O0.box = b := Option.some.inj (sourceP880L12327S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0020.rowP880L12327S1O0 p w inside
  · subst k
    have same : P880L12380S0O0.box = b := Option.some.inj (sourceP880L12380S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0020.rowP880L12380S0O0 p w inside
  · subst k
    have same : P880L12382S1O0.box = b := Option.some.inj (sourceP880L12382S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0020.rowP880L12382S1O0 p w inside
  · subst k
    have same : P880L12382S2O0.box = b := Option.some.inj (sourceP880L12382S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0020.rowP880L12382S2O0 p w inside
  · subst k
    have same : P880L12382S3O0.box = b := Option.some.inj (sourceP880L12382S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0020.rowP880L12382S3O0 p w inside
  · subst k
    have same : P880L12382S4O0.box = b := Option.some.inj (sourceP880L12382S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0020.rowP880L12382S4O0 p w inside
  · subst k
    have same : P880L12382S7O0.box = b := Option.some.inj (sourceP880L12382S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0020.rowP880L12382S7O0 p w inside
  · subst k
    have same : P880L12382S8O0.box = b := Option.some.inj (sourceP880L12382S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0020.rowP880L12382S8O0 p w inside
  · subst k
    have same : P880L12382S11O0.box = b := Option.some.inj (sourceP880L12382S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0020.rowP880L12382S11O0 p w inside
  · subst k
    have same : P880L12382S12O0.box = b := Option.some.inj (sourceP880L12382S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0020.rowP880L12382S12O0 p w inside
  · subst k
    have same : P880L12382S13O0.box = b := Option.some.inj (sourceP880L12382S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0020.rowP880L12382S13O0 p w inside
  · subst k
    have same : P880L12382S14O0.box = b := Option.some.inj (sourceP880L12382S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0020.rowP880L12382S14O0 p w inside
  · subst k
    have same : P880L12382S15O0.box = b := Option.some.inj (sourceP880L12382S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0020.rowP880L12382S15O0 p w inside
  · subst k
    have same : P880L12407S3O0.box = b := Option.some.inj (sourceP880L12407S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0020.rowP880L12407S3O0 p w inside
  · subst k
    have same : P880L12455S0O0.box = b := Option.some.inj (sourceP880L12455S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0020.rowP880L12455S0O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0880Block0020
