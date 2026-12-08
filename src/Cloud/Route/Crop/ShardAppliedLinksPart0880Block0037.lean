import Cloud.Route.Crop.AppliedLinksPart0880Block0037
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0880Block0037
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((880,21119,0,0),P880L21119S0O0.box),((880,21119,1,0),P880L21119S1O0.box),((880,21119,2,0),P880L21119S2O0.box),((880,21119,3,0),P880L21119S3O0.box),((880,21119,4,0),P880L21119S4O0.box),((880,21266,0,0),P880L21266S0O0.box),((880,21266,1,0),P880L21266S1O0.box),((880,21431,0,0),P880L21431S0O0.box),((880,21468,0,0),P880L21468S0O0.box),((880,21468,1,0),P880L21468S1O0.box),((880,21468,3,0),P880L21468S3O0.box),((880,21969,0,0),P880L21969S0O0.box),((880,21980,0,0),P880L21980S0O0.box),((880,21980,1,0),P880L21980S1O0.box),((880,21980,2,0),P880L21980S2O0.box),((880,21980,3,0),P880L21980S3O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP880L21119S0O0 : source (880,21119,0,0) = some P880L21119S0O0.box := by decide +kernel
theorem sourceP880L21119S1O0 : source (880,21119,1,0) = some P880L21119S1O0.box := by decide +kernel
theorem sourceP880L21119S2O0 : source (880,21119,2,0) = some P880L21119S2O0.box := by decide +kernel
theorem sourceP880L21119S3O0 : source (880,21119,3,0) = some P880L21119S3O0.box := by decide +kernel
theorem sourceP880L21119S4O0 : source (880,21119,4,0) = some P880L21119S4O0.box := by decide +kernel
theorem sourceP880L21266S0O0 : source (880,21266,0,0) = some P880L21266S0O0.box := by decide +kernel
theorem sourceP880L21266S1O0 : source (880,21266,1,0) = some P880L21266S1O0.box := by decide +kernel
theorem sourceP880L21431S0O0 : source (880,21431,0,0) = some P880L21431S0O0.box := by decide +kernel
theorem sourceP880L21468S0O0 : source (880,21468,0,0) = some P880L21468S0O0.box := by decide +kernel
theorem sourceP880L21468S1O0 : source (880,21468,1,0) = some P880L21468S1O0.box := by decide +kernel
theorem sourceP880L21468S3O0 : source (880,21468,3,0) = some P880L21468S3O0.box := by decide +kernel
theorem sourceP880L21969S0O0 : source (880,21969,0,0) = some P880L21969S0O0.box := by decide +kernel
theorem sourceP880L21980S0O0 : source (880,21980,0,0) = some P880L21980S0O0.box := by decide +kernel
theorem sourceP880L21980S1O0 : source (880,21980,1,0) = some P880L21980S1O0.box := by decide +kernel
theorem sourceP880L21980S2O0 : source (880,21980,2,0) = some P880L21980S2O0.box := by decide +kernel
theorem sourceP880L21980S3O0 : source (880,21980,3,0) = some P880L21980S3O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (880,21119,0,0) ∨ k = (880,21119,1,0) ∨ k = (880,21119,2,0) ∨ k = (880,21119,3,0) ∨ k = (880,21119,4,0) ∨ k = (880,21266,0,0) ∨ k = (880,21266,1,0) ∨ k = (880,21431,0,0) ∨ k = (880,21468,0,0) ∨ k = (880,21468,1,0) ∨ k = (880,21468,3,0) ∨ k = (880,21969,0,0) ∨ k = (880,21980,0,0) ∨ k = (880,21980,1,0) ∨ k = (880,21980,2,0) ∨ k = (880,21980,3,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0880.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P880L21119S0O0.box = b := Option.some.inj (sourceP880L21119S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0037.rowP880L21119S0O0 p w inside
  · subst k
    have same : P880L21119S1O0.box = b := Option.some.inj (sourceP880L21119S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0037.rowP880L21119S1O0 p w inside
  · subst k
    have same : P880L21119S2O0.box = b := Option.some.inj (sourceP880L21119S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0037.rowP880L21119S2O0 p w inside
  · subst k
    have same : P880L21119S3O0.box = b := Option.some.inj (sourceP880L21119S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0037.rowP880L21119S3O0 p w inside
  · subst k
    have same : P880L21119S4O0.box = b := Option.some.inj (sourceP880L21119S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0037.rowP880L21119S4O0 p w inside
  · subst k
    have same : P880L21266S0O0.box = b := Option.some.inj (sourceP880L21266S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0037.rowP880L21266S0O0 p w inside
  · subst k
    have same : P880L21266S1O0.box = b := Option.some.inj (sourceP880L21266S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0037.rowP880L21266S1O0 p w inside
  · subst k
    have same : P880L21431S0O0.box = b := Option.some.inj (sourceP880L21431S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0037.rowP880L21431S0O0 p w inside
  · subst k
    have same : P880L21468S0O0.box = b := Option.some.inj (sourceP880L21468S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0037.rowP880L21468S0O0 p w inside
  · subst k
    have same : P880L21468S1O0.box = b := Option.some.inj (sourceP880L21468S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0037.rowP880L21468S1O0 p w inside
  · subst k
    have same : P880L21468S3O0.box = b := Option.some.inj (sourceP880L21468S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0037.rowP880L21468S3O0 p w inside
  · subst k
    have same : P880L21969S0O0.box = b := Option.some.inj (sourceP880L21969S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0037.rowP880L21969S0O0 p w inside
  · subst k
    have same : P880L21980S0O0.box = b := Option.some.inj (sourceP880L21980S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0037.rowP880L21980S0O0 p w inside
  · subst k
    have same : P880L21980S1O0.box = b := Option.some.inj (sourceP880L21980S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0037.rowP880L21980S1O0 p w inside
  · subst k
    have same : P880L21980S2O0.box = b := Option.some.inj (sourceP880L21980S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0037.rowP880L21980S2O0 p w inside
  · subst k
    have same : P880L21980S3O0.box = b := Option.some.inj (sourceP880L21980S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0037.rowP880L21980S3O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0880Block0037
