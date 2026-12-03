import Cloud.Route.Crop.AppliedLinksPart0366Block0003
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0366Block0003
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((366,2758,4,0),P366L2758S4O0.box),((366,2758,5,0),P366L2758S5O0.box),((366,2971,1,0),P366L2971S1O0.box),((366,3014,0,0),P366L3014S0O0.box),((366,3014,1,0),P366L3014S1O0.box),((366,3525,3,0),P366L3525S3O0.box),((366,4976,2,0),P366L4976S2O0.box),((366,5254,4,0),P366L5254S4O0.box),((366,5254,5,0),P366L5254S5O0.box),((366,5510,0,0),P366L5510S0O0.box),((366,5510,1,0),P366L5510S1O0.box),((366,5604,0,0),P366L5604S0O0.box),((366,5604,1,0),P366L5604S1O0.box),((366,5604,2,0),P366L5604S2O0.box),((366,5706,0,0),P366L5706S0O0.box),((366,5706,1,0),P366L5706S1O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP366L2758S4O0 : source (366,2758,4,0) = some P366L2758S4O0.box := by decide +kernel
theorem sourceP366L2758S5O0 : source (366,2758,5,0) = some P366L2758S5O0.box := by decide +kernel
theorem sourceP366L2971S1O0 : source (366,2971,1,0) = some P366L2971S1O0.box := by decide +kernel
theorem sourceP366L3014S0O0 : source (366,3014,0,0) = some P366L3014S0O0.box := by decide +kernel
theorem sourceP366L3014S1O0 : source (366,3014,1,0) = some P366L3014S1O0.box := by decide +kernel
theorem sourceP366L3525S3O0 : source (366,3525,3,0) = some P366L3525S3O0.box := by decide +kernel
theorem sourceP366L4976S2O0 : source (366,4976,2,0) = some P366L4976S2O0.box := by decide +kernel
theorem sourceP366L5254S4O0 : source (366,5254,4,0) = some P366L5254S4O0.box := by decide +kernel
theorem sourceP366L5254S5O0 : source (366,5254,5,0) = some P366L5254S5O0.box := by decide +kernel
theorem sourceP366L5510S0O0 : source (366,5510,0,0) = some P366L5510S0O0.box := by decide +kernel
theorem sourceP366L5510S1O0 : source (366,5510,1,0) = some P366L5510S1O0.box := by decide +kernel
theorem sourceP366L5604S0O0 : source (366,5604,0,0) = some P366L5604S0O0.box := by decide +kernel
theorem sourceP366L5604S1O0 : source (366,5604,1,0) = some P366L5604S1O0.box := by decide +kernel
theorem sourceP366L5604S2O0 : source (366,5604,2,0) = some P366L5604S2O0.box := by decide +kernel
theorem sourceP366L5706S0O0 : source (366,5706,0,0) = some P366L5706S0O0.box := by decide +kernel
theorem sourceP366L5706S1O0 : source (366,5706,1,0) = some P366L5706S1O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (366,2758,4,0) ∨ k = (366,2758,5,0) ∨ k = (366,2971,1,0) ∨ k = (366,3014,0,0) ∨ k = (366,3014,1,0) ∨ k = (366,3525,3,0) ∨ k = (366,4976,2,0) ∨ k = (366,5254,4,0) ∨ k = (366,5254,5,0) ∨ k = (366,5510,0,0) ∨ k = (366,5510,1,0) ∨ k = (366,5604,0,0) ∨ k = (366,5604,1,0) ∨ k = (366,5604,2,0) ∨ k = (366,5706,0,0) ∨ k = (366,5706,1,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0366.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P366L2758S4O0.box = b := Option.some.inj (sourceP366L2758S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0003.rowP366L2758S4O0 p w inside
  · subst k
    have same : P366L2758S5O0.box = b := Option.some.inj (sourceP366L2758S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0003.rowP366L2758S5O0 p w inside
  · subst k
    have same : P366L2971S1O0.box = b := Option.some.inj (sourceP366L2971S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0003.rowP366L2971S1O0 p w inside
  · subst k
    have same : P366L3014S0O0.box = b := Option.some.inj (sourceP366L3014S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0003.rowP366L3014S0O0 p w inside
  · subst k
    have same : P366L3014S1O0.box = b := Option.some.inj (sourceP366L3014S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0003.rowP366L3014S1O0 p w inside
  · subst k
    have same : P366L3525S3O0.box = b := Option.some.inj (sourceP366L3525S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0003.rowP366L3525S3O0 p w inside
  · subst k
    have same : P366L4976S2O0.box = b := Option.some.inj (sourceP366L4976S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0003.rowP366L4976S2O0 p w inside
  · subst k
    have same : P366L5254S4O0.box = b := Option.some.inj (sourceP366L5254S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0003.rowP366L5254S4O0 p w inside
  · subst k
    have same : P366L5254S5O0.box = b := Option.some.inj (sourceP366L5254S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0003.rowP366L5254S5O0 p w inside
  · subst k
    have same : P366L5510S0O0.box = b := Option.some.inj (sourceP366L5510S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0003.rowP366L5510S0O0 p w inside
  · subst k
    have same : P366L5510S1O0.box = b := Option.some.inj (sourceP366L5510S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0003.rowP366L5510S1O0 p w inside
  · subst k
    have same : P366L5604S0O0.box = b := Option.some.inj (sourceP366L5604S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0003.rowP366L5604S0O0 p w inside
  · subst k
    have same : P366L5604S1O0.box = b := Option.some.inj (sourceP366L5604S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0003.rowP366L5604S1O0 p w inside
  · subst k
    have same : P366L5604S2O0.box = b := Option.some.inj (sourceP366L5604S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0003.rowP366L5604S2O0 p w inside
  · subst k
    have same : P366L5706S0O0.box = b := Option.some.inj (sourceP366L5706S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0003.rowP366L5706S0O0 p w inside
  · subst k
    have same : P366L5706S1O0.box = b := Option.some.inj (sourceP366L5706S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0003.rowP366L5706S1O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0366Block0003
