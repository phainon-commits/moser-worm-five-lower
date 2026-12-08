import Cloud.Route.Crop.AppliedLinksPart0880Block0007
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0880Block0007
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((880,10525,22,0),P880L10525S22O0.box),((880,10525,30,0),P880L10525S30O0.box),((880,11137,0,0),P880L11137S0O0.box),((880,11138,0,0),P880L11138S0O0.box),((880,11145,2,0),P880L11145S2O0.box),((880,11145,3,0),P880L11145S3O0.box),((880,11151,0,0),P880L11151S0O0.box),((880,11157,0,0),P880L11157S0O0.box),((880,11175,0,0),P880L11175S0O0.box),((880,11175,1,0),P880L11175S1O0.box),((880,11217,1,0),P880L11217S1O0.box),((880,11217,4,0),P880L11217S4O0.box),((880,11217,5,0),P880L11217S5O0.box),((880,11217,8,0),P880L11217S8O0.box),((880,11232,3,0),P880L11232S3O0.box),((880,11232,5,0),P880L11232S5O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP880L10525S22O0 : source (880,10525,22,0) = some P880L10525S22O0.box := by decide +kernel
theorem sourceP880L10525S30O0 : source (880,10525,30,0) = some P880L10525S30O0.box := by decide +kernel
theorem sourceP880L11137S0O0 : source (880,11137,0,0) = some P880L11137S0O0.box := by decide +kernel
theorem sourceP880L11138S0O0 : source (880,11138,0,0) = some P880L11138S0O0.box := by decide +kernel
theorem sourceP880L11145S2O0 : source (880,11145,2,0) = some P880L11145S2O0.box := by decide +kernel
theorem sourceP880L11145S3O0 : source (880,11145,3,0) = some P880L11145S3O0.box := by decide +kernel
theorem sourceP880L11151S0O0 : source (880,11151,0,0) = some P880L11151S0O0.box := by decide +kernel
theorem sourceP880L11157S0O0 : source (880,11157,0,0) = some P880L11157S0O0.box := by decide +kernel
theorem sourceP880L11175S0O0 : source (880,11175,0,0) = some P880L11175S0O0.box := by decide +kernel
theorem sourceP880L11175S1O0 : source (880,11175,1,0) = some P880L11175S1O0.box := by decide +kernel
theorem sourceP880L11217S1O0 : source (880,11217,1,0) = some P880L11217S1O0.box := by decide +kernel
theorem sourceP880L11217S4O0 : source (880,11217,4,0) = some P880L11217S4O0.box := by decide +kernel
theorem sourceP880L11217S5O0 : source (880,11217,5,0) = some P880L11217S5O0.box := by decide +kernel
theorem sourceP880L11217S8O0 : source (880,11217,8,0) = some P880L11217S8O0.box := by decide +kernel
theorem sourceP880L11232S3O0 : source (880,11232,3,0) = some P880L11232S3O0.box := by decide +kernel
theorem sourceP880L11232S5O0 : source (880,11232,5,0) = some P880L11232S5O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (880,10525,22,0) ∨ k = (880,10525,30,0) ∨ k = (880,11137,0,0) ∨ k = (880,11138,0,0) ∨ k = (880,11145,2,0) ∨ k = (880,11145,3,0) ∨ k = (880,11151,0,0) ∨ k = (880,11157,0,0) ∨ k = (880,11175,0,0) ∨ k = (880,11175,1,0) ∨ k = (880,11217,1,0) ∨ k = (880,11217,4,0) ∨ k = (880,11217,5,0) ∨ k = (880,11217,8,0) ∨ k = (880,11232,3,0) ∨ k = (880,11232,5,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0880.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P880L10525S22O0.box = b := Option.some.inj (sourceP880L10525S22O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0007.rowP880L10525S22O0 p w inside
  · subst k
    have same : P880L10525S30O0.box = b := Option.some.inj (sourceP880L10525S30O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0007.rowP880L10525S30O0 p w inside
  · subst k
    have same : P880L11137S0O0.box = b := Option.some.inj (sourceP880L11137S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0007.rowP880L11137S0O0 p w inside
  · subst k
    have same : P880L11138S0O0.box = b := Option.some.inj (sourceP880L11138S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0007.rowP880L11138S0O0 p w inside
  · subst k
    have same : P880L11145S2O0.box = b := Option.some.inj (sourceP880L11145S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0007.rowP880L11145S2O0 p w inside
  · subst k
    have same : P880L11145S3O0.box = b := Option.some.inj (sourceP880L11145S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0007.rowP880L11145S3O0 p w inside
  · subst k
    have same : P880L11151S0O0.box = b := Option.some.inj (sourceP880L11151S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0007.rowP880L11151S0O0 p w inside
  · subst k
    have same : P880L11157S0O0.box = b := Option.some.inj (sourceP880L11157S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0007.rowP880L11157S0O0 p w inside
  · subst k
    have same : P880L11175S0O0.box = b := Option.some.inj (sourceP880L11175S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0007.rowP880L11175S0O0 p w inside
  · subst k
    have same : P880L11175S1O0.box = b := Option.some.inj (sourceP880L11175S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0007.rowP880L11175S1O0 p w inside
  · subst k
    have same : P880L11217S1O0.box = b := Option.some.inj (sourceP880L11217S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0007.rowP880L11217S1O0 p w inside
  · subst k
    have same : P880L11217S4O0.box = b := Option.some.inj (sourceP880L11217S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0007.rowP880L11217S4O0 p w inside
  · subst k
    have same : P880L11217S5O0.box = b := Option.some.inj (sourceP880L11217S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0007.rowP880L11217S5O0 p w inside
  · subst k
    have same : P880L11217S8O0.box = b := Option.some.inj (sourceP880L11217S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0007.rowP880L11217S8O0 p w inside
  · subst k
    have same : P880L11232S3O0.box = b := Option.some.inj (sourceP880L11232S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0007.rowP880L11232S3O0 p w inside
  · subst k
    have same : P880L11232S5O0.box = b := Option.some.inj (sourceP880L11232S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0007.rowP880L11232S5O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0880Block0007
