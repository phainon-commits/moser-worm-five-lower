import Cloud.Route.Crop.AppliedLinksPart0880Block0022
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0880Block0022
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((880,12510,3,0),P880L12510S3O0.box),((880,12512,0,0),P880L12512S0O0.box),((880,12651,7,0),P880L12651S7O0.box),((880,12654,1,0),P880L12654S1O0.box),((880,12654,2,0),P880L12654S2O0.box),((880,12661,5,0),P880L12661S5O0.box),((880,12664,0,0),P880L12664S0O0.box),((880,12674,0,0),P880L12674S0O0.box),((880,12680,16,0),P880L12680S16O0.box),((880,12680,17,0),P880L12680S17O0.box),((880,12680,18,0),P880L12680S18O0.box),((880,12680,19,0),P880L12680S19O0.box),((880,12680,20,0),P880L12680S20O0.box),((880,12680,21,0),P880L12680S21O0.box),((880,12680,22,0),P880L12680S22O0.box),((880,12680,23,0),P880L12680S23O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP880L12510S3O0 : source (880,12510,3,0) = some P880L12510S3O0.box := by decide +kernel
theorem sourceP880L12512S0O0 : source (880,12512,0,0) = some P880L12512S0O0.box := by decide +kernel
theorem sourceP880L12651S7O0 : source (880,12651,7,0) = some P880L12651S7O0.box := by decide +kernel
theorem sourceP880L12654S1O0 : source (880,12654,1,0) = some P880L12654S1O0.box := by decide +kernel
theorem sourceP880L12654S2O0 : source (880,12654,2,0) = some P880L12654S2O0.box := by decide +kernel
theorem sourceP880L12661S5O0 : source (880,12661,5,0) = some P880L12661S5O0.box := by decide +kernel
theorem sourceP880L12664S0O0 : source (880,12664,0,0) = some P880L12664S0O0.box := by decide +kernel
theorem sourceP880L12674S0O0 : source (880,12674,0,0) = some P880L12674S0O0.box := by decide +kernel
theorem sourceP880L12680S16O0 : source (880,12680,16,0) = some P880L12680S16O0.box := by decide +kernel
theorem sourceP880L12680S17O0 : source (880,12680,17,0) = some P880L12680S17O0.box := by decide +kernel
theorem sourceP880L12680S18O0 : source (880,12680,18,0) = some P880L12680S18O0.box := by decide +kernel
theorem sourceP880L12680S19O0 : source (880,12680,19,0) = some P880L12680S19O0.box := by decide +kernel
theorem sourceP880L12680S20O0 : source (880,12680,20,0) = some P880L12680S20O0.box := by decide +kernel
theorem sourceP880L12680S21O0 : source (880,12680,21,0) = some P880L12680S21O0.box := by decide +kernel
theorem sourceP880L12680S22O0 : source (880,12680,22,0) = some P880L12680S22O0.box := by decide +kernel
theorem sourceP880L12680S23O0 : source (880,12680,23,0) = some P880L12680S23O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (880,12510,3,0) ∨ k = (880,12512,0,0) ∨ k = (880,12651,7,0) ∨ k = (880,12654,1,0) ∨ k = (880,12654,2,0) ∨ k = (880,12661,5,0) ∨ k = (880,12664,0,0) ∨ k = (880,12674,0,0) ∨ k = (880,12680,16,0) ∨ k = (880,12680,17,0) ∨ k = (880,12680,18,0) ∨ k = (880,12680,19,0) ∨ k = (880,12680,20,0) ∨ k = (880,12680,21,0) ∨ k = (880,12680,22,0) ∨ k = (880,12680,23,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0880.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P880L12510S3O0.box = b := Option.some.inj (sourceP880L12510S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0022.rowP880L12510S3O0 p w inside
  · subst k
    have same : P880L12512S0O0.box = b := Option.some.inj (sourceP880L12512S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0022.rowP880L12512S0O0 p w inside
  · subst k
    have same : P880L12651S7O0.box = b := Option.some.inj (sourceP880L12651S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0022.rowP880L12651S7O0 p w inside
  · subst k
    have same : P880L12654S1O0.box = b := Option.some.inj (sourceP880L12654S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0022.rowP880L12654S1O0 p w inside
  · subst k
    have same : P880L12654S2O0.box = b := Option.some.inj (sourceP880L12654S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0022.rowP880L12654S2O0 p w inside
  · subst k
    have same : P880L12661S5O0.box = b := Option.some.inj (sourceP880L12661S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0022.rowP880L12661S5O0 p w inside
  · subst k
    have same : P880L12664S0O0.box = b := Option.some.inj (sourceP880L12664S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0022.rowP880L12664S0O0 p w inside
  · subst k
    have same : P880L12674S0O0.box = b := Option.some.inj (sourceP880L12674S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0022.rowP880L12674S0O0 p w inside
  · subst k
    have same : P880L12680S16O0.box = b := Option.some.inj (sourceP880L12680S16O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0022.rowP880L12680S16O0 p w inside
  · subst k
    have same : P880L12680S17O0.box = b := Option.some.inj (sourceP880L12680S17O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0022.rowP880L12680S17O0 p w inside
  · subst k
    have same : P880L12680S18O0.box = b := Option.some.inj (sourceP880L12680S18O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0022.rowP880L12680S18O0 p w inside
  · subst k
    have same : P880L12680S19O0.box = b := Option.some.inj (sourceP880L12680S19O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0022.rowP880L12680S19O0 p w inside
  · subst k
    have same : P880L12680S20O0.box = b := Option.some.inj (sourceP880L12680S20O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0022.rowP880L12680S20O0 p w inside
  · subst k
    have same : P880L12680S21O0.box = b := Option.some.inj (sourceP880L12680S21O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0022.rowP880L12680S21O0 p w inside
  · subst k
    have same : P880L12680S22O0.box = b := Option.some.inj (sourceP880L12680S22O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0022.rowP880L12680S22O0 p w inside
  · subst k
    have same : P880L12680S23O0.box = b := Option.some.inj (sourceP880L12680S23O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0022.rowP880L12680S23O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0880Block0022
