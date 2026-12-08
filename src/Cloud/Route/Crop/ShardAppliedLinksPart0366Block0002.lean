import Cloud.Route.Crop.AppliedLinksPart0366Block0002
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0366Block0002
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((366,2324,2,0),P366L2324S2O0.box),((366,2324,3,0),P366L2324S3O0.box),((366,2324,4,0),P366L2324S4O0.box),((366,2324,5,0),P366L2324S5O0.box),((366,2324,6,0),P366L2324S6O0.box),((366,2324,7,0),P366L2324S7O0.box),((366,2324,8,0),P366L2324S8O0.box),((366,2324,9,0),P366L2324S9O0.box),((366,2324,10,0),P366L2324S10O0.box),((366,2471,0,0),P366L2471S0O0.box),((366,2471,1,0),P366L2471S1O0.box),((366,2664,0,0),P366L2664S0O0.box),((366,2664,4,0),P366L2664S4O0.box),((366,2664,6,0),P366L2664S6O0.box),((366,2758,0,0),P366L2758S0O0.box),((366,2758,2,0),P366L2758S2O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP366L2324S2O0 : source (366,2324,2,0) = some P366L2324S2O0.box := by decide +kernel
theorem sourceP366L2324S3O0 : source (366,2324,3,0) = some P366L2324S3O0.box := by decide +kernel
theorem sourceP366L2324S4O0 : source (366,2324,4,0) = some P366L2324S4O0.box := by decide +kernel
theorem sourceP366L2324S5O0 : source (366,2324,5,0) = some P366L2324S5O0.box := by decide +kernel
theorem sourceP366L2324S6O0 : source (366,2324,6,0) = some P366L2324S6O0.box := by decide +kernel
theorem sourceP366L2324S7O0 : source (366,2324,7,0) = some P366L2324S7O0.box := by decide +kernel
theorem sourceP366L2324S8O0 : source (366,2324,8,0) = some P366L2324S8O0.box := by decide +kernel
theorem sourceP366L2324S9O0 : source (366,2324,9,0) = some P366L2324S9O0.box := by decide +kernel
theorem sourceP366L2324S10O0 : source (366,2324,10,0) = some P366L2324S10O0.box := by decide +kernel
theorem sourceP366L2471S0O0 : source (366,2471,0,0) = some P366L2471S0O0.box := by decide +kernel
theorem sourceP366L2471S1O0 : source (366,2471,1,0) = some P366L2471S1O0.box := by decide +kernel
theorem sourceP366L2664S0O0 : source (366,2664,0,0) = some P366L2664S0O0.box := by decide +kernel
theorem sourceP366L2664S4O0 : source (366,2664,4,0) = some P366L2664S4O0.box := by decide +kernel
theorem sourceP366L2664S6O0 : source (366,2664,6,0) = some P366L2664S6O0.box := by decide +kernel
theorem sourceP366L2758S0O0 : source (366,2758,0,0) = some P366L2758S0O0.box := by decide +kernel
theorem sourceP366L2758S2O0 : source (366,2758,2,0) = some P366L2758S2O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (366,2324,2,0) ∨ k = (366,2324,3,0) ∨ k = (366,2324,4,0) ∨ k = (366,2324,5,0) ∨ k = (366,2324,6,0) ∨ k = (366,2324,7,0) ∨ k = (366,2324,8,0) ∨ k = (366,2324,9,0) ∨ k = (366,2324,10,0) ∨ k = (366,2471,0,0) ∨ k = (366,2471,1,0) ∨ k = (366,2664,0,0) ∨ k = (366,2664,4,0) ∨ k = (366,2664,6,0) ∨ k = (366,2758,0,0) ∨ k = (366,2758,2,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0366.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P366L2324S2O0.box = b := Option.some.inj (sourceP366L2324S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0002.rowP366L2324S2O0 p w inside
  · subst k
    have same : P366L2324S3O0.box = b := Option.some.inj (sourceP366L2324S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0002.rowP366L2324S3O0 p w inside
  · subst k
    have same : P366L2324S4O0.box = b := Option.some.inj (sourceP366L2324S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0002.rowP366L2324S4O0 p w inside
  · subst k
    have same : P366L2324S5O0.box = b := Option.some.inj (sourceP366L2324S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0002.rowP366L2324S5O0 p w inside
  · subst k
    have same : P366L2324S6O0.box = b := Option.some.inj (sourceP366L2324S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0002.rowP366L2324S6O0 p w inside
  · subst k
    have same : P366L2324S7O0.box = b := Option.some.inj (sourceP366L2324S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0002.rowP366L2324S7O0 p w inside
  · subst k
    have same : P366L2324S8O0.box = b := Option.some.inj (sourceP366L2324S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0002.rowP366L2324S8O0 p w inside
  · subst k
    have same : P366L2324S9O0.box = b := Option.some.inj (sourceP366L2324S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0002.rowP366L2324S9O0 p w inside
  · subst k
    have same : P366L2324S10O0.box = b := Option.some.inj (sourceP366L2324S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0002.rowP366L2324S10O0 p w inside
  · subst k
    have same : P366L2471S0O0.box = b := Option.some.inj (sourceP366L2471S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0002.rowP366L2471S0O0 p w inside
  · subst k
    have same : P366L2471S1O0.box = b := Option.some.inj (sourceP366L2471S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0002.rowP366L2471S1O0 p w inside
  · subst k
    have same : P366L2664S0O0.box = b := Option.some.inj (sourceP366L2664S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0002.rowP366L2664S0O0 p w inside
  · subst k
    have same : P366L2664S4O0.box = b := Option.some.inj (sourceP366L2664S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0002.rowP366L2664S4O0 p w inside
  · subst k
    have same : P366L2664S6O0.box = b := Option.some.inj (sourceP366L2664S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0002.rowP366L2664S6O0 p w inside
  · subst k
    have same : P366L2758S0O0.box = b := Option.some.inj (sourceP366L2758S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0002.rowP366L2758S0O0 p w inside
  · subst k
    have same : P366L2758S2O0.box = b := Option.some.inj (sourceP366L2758S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0002.rowP366L2758S2O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0366Block0002
