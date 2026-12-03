import Cloud.Route.Crop.AppliedLinksPart0366Block0011
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0366Block0011
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((366,9736,0,0),P366L9736S0O0.box),((366,9736,1,0),P366L9736S1O0.box),((366,9736,2,0),P366L9736S2O0.box),((366,9736,3,0),P366L9736S3O0.box),((366,9736,4,0),P366L9736S4O0.box),((366,9736,5,0),P366L9736S5O0.box),((366,9740,0,0),P366L9740S0O0.box),((366,9740,2,0),P366L9740S2O0.box),((366,9740,3,0),P366L9740S3O0.box),((366,9740,4,0),P366L9740S4O0.box),((366,9743,1,0),P366L9743S1O0.box),((366,9743,4,0),P366L9743S4O0.box),((366,9804,0,0),P366L9804S0O0.box),((366,9830,0,0),P366L9830S0O0.box),((366,9897,0,0),P366L9897S0O0.box),((366,9897,1,0),P366L9897S1O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP366L9736S0O0 : source (366,9736,0,0) = some P366L9736S0O0.box := by decide +kernel
theorem sourceP366L9736S1O0 : source (366,9736,1,0) = some P366L9736S1O0.box := by decide +kernel
theorem sourceP366L9736S2O0 : source (366,9736,2,0) = some P366L9736S2O0.box := by decide +kernel
theorem sourceP366L9736S3O0 : source (366,9736,3,0) = some P366L9736S3O0.box := by decide +kernel
theorem sourceP366L9736S4O0 : source (366,9736,4,0) = some P366L9736S4O0.box := by decide +kernel
theorem sourceP366L9736S5O0 : source (366,9736,5,0) = some P366L9736S5O0.box := by decide +kernel
theorem sourceP366L9740S0O0 : source (366,9740,0,0) = some P366L9740S0O0.box := by decide +kernel
theorem sourceP366L9740S2O0 : source (366,9740,2,0) = some P366L9740S2O0.box := by decide +kernel
theorem sourceP366L9740S3O0 : source (366,9740,3,0) = some P366L9740S3O0.box := by decide +kernel
theorem sourceP366L9740S4O0 : source (366,9740,4,0) = some P366L9740S4O0.box := by decide +kernel
theorem sourceP366L9743S1O0 : source (366,9743,1,0) = some P366L9743S1O0.box := by decide +kernel
theorem sourceP366L9743S4O0 : source (366,9743,4,0) = some P366L9743S4O0.box := by decide +kernel
theorem sourceP366L9804S0O0 : source (366,9804,0,0) = some P366L9804S0O0.box := by decide +kernel
theorem sourceP366L9830S0O0 : source (366,9830,0,0) = some P366L9830S0O0.box := by decide +kernel
theorem sourceP366L9897S0O0 : source (366,9897,0,0) = some P366L9897S0O0.box := by decide +kernel
theorem sourceP366L9897S1O0 : source (366,9897,1,0) = some P366L9897S1O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (366,9736,0,0) ∨ k = (366,9736,1,0) ∨ k = (366,9736,2,0) ∨ k = (366,9736,3,0) ∨ k = (366,9736,4,0) ∨ k = (366,9736,5,0) ∨ k = (366,9740,0,0) ∨ k = (366,9740,2,0) ∨ k = (366,9740,3,0) ∨ k = (366,9740,4,0) ∨ k = (366,9743,1,0) ∨ k = (366,9743,4,0) ∨ k = (366,9804,0,0) ∨ k = (366,9830,0,0) ∨ k = (366,9897,0,0) ∨ k = (366,9897,1,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0366.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P366L9736S0O0.box = b := Option.some.inj (sourceP366L9736S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0011.rowP366L9736S0O0 p w inside
  · subst k
    have same : P366L9736S1O0.box = b := Option.some.inj (sourceP366L9736S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0011.rowP366L9736S1O0 p w inside
  · subst k
    have same : P366L9736S2O0.box = b := Option.some.inj (sourceP366L9736S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0011.rowP366L9736S2O0 p w inside
  · subst k
    have same : P366L9736S3O0.box = b := Option.some.inj (sourceP366L9736S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0011.rowP366L9736S3O0 p w inside
  · subst k
    have same : P366L9736S4O0.box = b := Option.some.inj (sourceP366L9736S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0011.rowP366L9736S4O0 p w inside
  · subst k
    have same : P366L9736S5O0.box = b := Option.some.inj (sourceP366L9736S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0011.rowP366L9736S5O0 p w inside
  · subst k
    have same : P366L9740S0O0.box = b := Option.some.inj (sourceP366L9740S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0011.rowP366L9740S0O0 p w inside
  · subst k
    have same : P366L9740S2O0.box = b := Option.some.inj (sourceP366L9740S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0011.rowP366L9740S2O0 p w inside
  · subst k
    have same : P366L9740S3O0.box = b := Option.some.inj (sourceP366L9740S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0011.rowP366L9740S3O0 p w inside
  · subst k
    have same : P366L9740S4O0.box = b := Option.some.inj (sourceP366L9740S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0011.rowP366L9740S4O0 p w inside
  · subst k
    have same : P366L9743S1O0.box = b := Option.some.inj (sourceP366L9743S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0011.rowP366L9743S1O0 p w inside
  · subst k
    have same : P366L9743S4O0.box = b := Option.some.inj (sourceP366L9743S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0011.rowP366L9743S4O0 p w inside
  · subst k
    have same : P366L9804S0O0.box = b := Option.some.inj (sourceP366L9804S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0011.rowP366L9804S0O0 p w inside
  · subst k
    have same : P366L9830S0O0.box = b := Option.some.inj (sourceP366L9830S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0011.rowP366L9830S0O0 p w inside
  · subst k
    have same : P366L9897S0O0.box = b := Option.some.inj (sourceP366L9897S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0011.rowP366L9897S0O0 p w inside
  · subst k
    have same : P366L9897S1O0.box = b := Option.some.inj (sourceP366L9897S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0011.rowP366L9897S1O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0366Block0011
