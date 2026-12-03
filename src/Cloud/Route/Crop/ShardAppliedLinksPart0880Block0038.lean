import Cloud.Route.Crop.AppliedLinksPart0880Block0038
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0880Block0038
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((880,22074,1,0),P880L22074S1O0.box),((880,22074,2,0),P880L22074S2O0.box),((880,22074,3,0),P880L22074S3O0.box),((880,22074,4,0),P880L22074S4O0.box),((880,22074,5,0),P880L22074S5O0.box),((880,22110,0,0),P880L22110S0O0.box),((880,22270,0,0),P880L22270S0O0.box),((880,22373,2,0),P880L22373S2O0.box),((880,22373,5,0),P880L22373S5O0.box),((880,22382,1,0),P880L22382S1O0.box),((880,22382,2,0),P880L22382S2O0.box),((880,22382,3,0),P880L22382S3O0.box),((880,22434,0,0),P880L22434S0O0.box),((880,22434,1,0),P880L22434S1O0.box),((880,22439,0,0),P880L22439S0O0.box),((880,22439,1,0),P880L22439S1O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP880L22074S1O0 : source (880,22074,1,0) = some P880L22074S1O0.box := by decide +kernel
theorem sourceP880L22074S2O0 : source (880,22074,2,0) = some P880L22074S2O0.box := by decide +kernel
theorem sourceP880L22074S3O0 : source (880,22074,3,0) = some P880L22074S3O0.box := by decide +kernel
theorem sourceP880L22074S4O0 : source (880,22074,4,0) = some P880L22074S4O0.box := by decide +kernel
theorem sourceP880L22074S5O0 : source (880,22074,5,0) = some P880L22074S5O0.box := by decide +kernel
theorem sourceP880L22110S0O0 : source (880,22110,0,0) = some P880L22110S0O0.box := by decide +kernel
theorem sourceP880L22270S0O0 : source (880,22270,0,0) = some P880L22270S0O0.box := by decide +kernel
theorem sourceP880L22373S2O0 : source (880,22373,2,0) = some P880L22373S2O0.box := by decide +kernel
theorem sourceP880L22373S5O0 : source (880,22373,5,0) = some P880L22373S5O0.box := by decide +kernel
theorem sourceP880L22382S1O0 : source (880,22382,1,0) = some P880L22382S1O0.box := by decide +kernel
theorem sourceP880L22382S2O0 : source (880,22382,2,0) = some P880L22382S2O0.box := by decide +kernel
theorem sourceP880L22382S3O0 : source (880,22382,3,0) = some P880L22382S3O0.box := by decide +kernel
theorem sourceP880L22434S0O0 : source (880,22434,0,0) = some P880L22434S0O0.box := by decide +kernel
theorem sourceP880L22434S1O0 : source (880,22434,1,0) = some P880L22434S1O0.box := by decide +kernel
theorem sourceP880L22439S0O0 : source (880,22439,0,0) = some P880L22439S0O0.box := by decide +kernel
theorem sourceP880L22439S1O0 : source (880,22439,1,0) = some P880L22439S1O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (880,22074,1,0) ∨ k = (880,22074,2,0) ∨ k = (880,22074,3,0) ∨ k = (880,22074,4,0) ∨ k = (880,22074,5,0) ∨ k = (880,22110,0,0) ∨ k = (880,22270,0,0) ∨ k = (880,22373,2,0) ∨ k = (880,22373,5,0) ∨ k = (880,22382,1,0) ∨ k = (880,22382,2,0) ∨ k = (880,22382,3,0) ∨ k = (880,22434,0,0) ∨ k = (880,22434,1,0) ∨ k = (880,22439,0,0) ∨ k = (880,22439,1,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0880.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P880L22074S1O0.box = b := Option.some.inj (sourceP880L22074S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0038.rowP880L22074S1O0 p w inside
  · subst k
    have same : P880L22074S2O0.box = b := Option.some.inj (sourceP880L22074S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0038.rowP880L22074S2O0 p w inside
  · subst k
    have same : P880L22074S3O0.box = b := Option.some.inj (sourceP880L22074S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0038.rowP880L22074S3O0 p w inside
  · subst k
    have same : P880L22074S4O0.box = b := Option.some.inj (sourceP880L22074S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0038.rowP880L22074S4O0 p w inside
  · subst k
    have same : P880L22074S5O0.box = b := Option.some.inj (sourceP880L22074S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0038.rowP880L22074S5O0 p w inside
  · subst k
    have same : P880L22110S0O0.box = b := Option.some.inj (sourceP880L22110S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0038.rowP880L22110S0O0 p w inside
  · subst k
    have same : P880L22270S0O0.box = b := Option.some.inj (sourceP880L22270S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0038.rowP880L22270S0O0 p w inside
  · subst k
    have same : P880L22373S2O0.box = b := Option.some.inj (sourceP880L22373S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0038.rowP880L22373S2O0 p w inside
  · subst k
    have same : P880L22373S5O0.box = b := Option.some.inj (sourceP880L22373S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0038.rowP880L22373S5O0 p w inside
  · subst k
    have same : P880L22382S1O0.box = b := Option.some.inj (sourceP880L22382S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0038.rowP880L22382S1O0 p w inside
  · subst k
    have same : P880L22382S2O0.box = b := Option.some.inj (sourceP880L22382S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0038.rowP880L22382S2O0 p w inside
  · subst k
    have same : P880L22382S3O0.box = b := Option.some.inj (sourceP880L22382S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0038.rowP880L22382S3O0 p w inside
  · subst k
    have same : P880L22434S0O0.box = b := Option.some.inj (sourceP880L22434S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0038.rowP880L22434S0O0 p w inside
  · subst k
    have same : P880L22434S1O0.box = b := Option.some.inj (sourceP880L22434S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0038.rowP880L22434S1O0 p w inside
  · subst k
    have same : P880L22439S0O0.box = b := Option.some.inj (sourceP880L22439S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0038.rowP880L22439S0O0 p w inside
  · subst k
    have same : P880L22439S1O0.box = b := Option.some.inj (sourceP880L22439S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0038.rowP880L22439S1O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0880Block0038
