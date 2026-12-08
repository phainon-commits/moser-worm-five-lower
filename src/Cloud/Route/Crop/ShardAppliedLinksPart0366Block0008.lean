import Cloud.Route.Crop.AppliedLinksPart0366Block0008
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0366Block0008
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((366,8906,3,0),P366L8906S3O0.box),((366,8935,2,0),P366L8935S2O0.box),((366,9231,0,0),P366L9231S0O0.box),((366,9247,5,0),P366L9247S5O0.box),((366,9247,7,0),P366L9247S7O0.box),((366,9247,8,0),P366L9247S8O0.box),((366,9440,1,0),P366L9440S1O0.box),((366,9452,0,0),P366L9452S0O0.box),((366,9452,1,0),P366L9452S1O0.box),((366,9452,2,0),P366L9452S2O0.box),((366,9452,3,0),P366L9452S3O0.box),((366,9452,4,0),P366L9452S4O0.box),((366,9452,5,0),P366L9452S5O0.box),((366,9452,6,0),P366L9452S6O0.box),((366,9452,7,0),P366L9452S7O0.box),((366,9452,8,0),P366L9452S8O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP366L8906S3O0 : source (366,8906,3,0) = some P366L8906S3O0.box := by decide +kernel
theorem sourceP366L8935S2O0 : source (366,8935,2,0) = some P366L8935S2O0.box := by decide +kernel
theorem sourceP366L9231S0O0 : source (366,9231,0,0) = some P366L9231S0O0.box := by decide +kernel
theorem sourceP366L9247S5O0 : source (366,9247,5,0) = some P366L9247S5O0.box := by decide +kernel
theorem sourceP366L9247S7O0 : source (366,9247,7,0) = some P366L9247S7O0.box := by decide +kernel
theorem sourceP366L9247S8O0 : source (366,9247,8,0) = some P366L9247S8O0.box := by decide +kernel
theorem sourceP366L9440S1O0 : source (366,9440,1,0) = some P366L9440S1O0.box := by decide +kernel
theorem sourceP366L9452S0O0 : source (366,9452,0,0) = some P366L9452S0O0.box := by decide +kernel
theorem sourceP366L9452S1O0 : source (366,9452,1,0) = some P366L9452S1O0.box := by decide +kernel
theorem sourceP366L9452S2O0 : source (366,9452,2,0) = some P366L9452S2O0.box := by decide +kernel
theorem sourceP366L9452S3O0 : source (366,9452,3,0) = some P366L9452S3O0.box := by decide +kernel
theorem sourceP366L9452S4O0 : source (366,9452,4,0) = some P366L9452S4O0.box := by decide +kernel
theorem sourceP366L9452S5O0 : source (366,9452,5,0) = some P366L9452S5O0.box := by decide +kernel
theorem sourceP366L9452S6O0 : source (366,9452,6,0) = some P366L9452S6O0.box := by decide +kernel
theorem sourceP366L9452S7O0 : source (366,9452,7,0) = some P366L9452S7O0.box := by decide +kernel
theorem sourceP366L9452S8O0 : source (366,9452,8,0) = some P366L9452S8O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (366,8906,3,0) ∨ k = (366,8935,2,0) ∨ k = (366,9231,0,0) ∨ k = (366,9247,5,0) ∨ k = (366,9247,7,0) ∨ k = (366,9247,8,0) ∨ k = (366,9440,1,0) ∨ k = (366,9452,0,0) ∨ k = (366,9452,1,0) ∨ k = (366,9452,2,0) ∨ k = (366,9452,3,0) ∨ k = (366,9452,4,0) ∨ k = (366,9452,5,0) ∨ k = (366,9452,6,0) ∨ k = (366,9452,7,0) ∨ k = (366,9452,8,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0366.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P366L8906S3O0.box = b := Option.some.inj (sourceP366L8906S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0008.rowP366L8906S3O0 p w inside
  · subst k
    have same : P366L8935S2O0.box = b := Option.some.inj (sourceP366L8935S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0008.rowP366L8935S2O0 p w inside
  · subst k
    have same : P366L9231S0O0.box = b := Option.some.inj (sourceP366L9231S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0008.rowP366L9231S0O0 p w inside
  · subst k
    have same : P366L9247S5O0.box = b := Option.some.inj (sourceP366L9247S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0008.rowP366L9247S5O0 p w inside
  · subst k
    have same : P366L9247S7O0.box = b := Option.some.inj (sourceP366L9247S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0008.rowP366L9247S7O0 p w inside
  · subst k
    have same : P366L9247S8O0.box = b := Option.some.inj (sourceP366L9247S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0008.rowP366L9247S8O0 p w inside
  · subst k
    have same : P366L9440S1O0.box = b := Option.some.inj (sourceP366L9440S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0008.rowP366L9440S1O0 p w inside
  · subst k
    have same : P366L9452S0O0.box = b := Option.some.inj (sourceP366L9452S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0008.rowP366L9452S0O0 p w inside
  · subst k
    have same : P366L9452S1O0.box = b := Option.some.inj (sourceP366L9452S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0008.rowP366L9452S1O0 p w inside
  · subst k
    have same : P366L9452S2O0.box = b := Option.some.inj (sourceP366L9452S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0008.rowP366L9452S2O0 p w inside
  · subst k
    have same : P366L9452S3O0.box = b := Option.some.inj (sourceP366L9452S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0008.rowP366L9452S3O0 p w inside
  · subst k
    have same : P366L9452S4O0.box = b := Option.some.inj (sourceP366L9452S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0008.rowP366L9452S4O0 p w inside
  · subst k
    have same : P366L9452S5O0.box = b := Option.some.inj (sourceP366L9452S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0008.rowP366L9452S5O0 p w inside
  · subst k
    have same : P366L9452S6O0.box = b := Option.some.inj (sourceP366L9452S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0008.rowP366L9452S6O0 p w inside
  · subst k
    have same : P366L9452S7O0.box = b := Option.some.inj (sourceP366L9452S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0008.rowP366L9452S7O0 p w inside
  · subst k
    have same : P366L9452S8O0.box = b := Option.some.inj (sourceP366L9452S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0008.rowP366L9452S8O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0366Block0008
