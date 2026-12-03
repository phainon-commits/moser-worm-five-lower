import Cloud.Route.Crop.AppliedLinksPart0366Block0009
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0366Block0009
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((366,9452,9,0),P366L9452S9O0.box),((366,9452,10,0),P366L9452S10O0.box),((366,9452,11,0),P366L9452S11O0.box),((366,9452,12,0),P366L9452S12O0.box),((366,9452,13,0),P366L9452S13O0.box),((366,9452,14,0),P366L9452S14O0.box),((366,9464,0,0),P366L9464S0O0.box),((366,9464,1,0),P366L9464S1O0.box),((366,9464,2,0),P366L9464S2O0.box),((366,9464,3,0),P366L9464S3O0.box),((366,9464,4,0),P366L9464S4O0.box),((366,9464,7,0),P366L9464S7O0.box),((366,9464,8,0),P366L9464S8O0.box),((366,9464,9,0),P366L9464S9O0.box),((366,9464,10,0),P366L9464S10O0.box),((366,9684,0,0),P366L9684S0O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP366L9452S9O0 : source (366,9452,9,0) = some P366L9452S9O0.box := by decide +kernel
theorem sourceP366L9452S10O0 : source (366,9452,10,0) = some P366L9452S10O0.box := by decide +kernel
theorem sourceP366L9452S11O0 : source (366,9452,11,0) = some P366L9452S11O0.box := by decide +kernel
theorem sourceP366L9452S12O0 : source (366,9452,12,0) = some P366L9452S12O0.box := by decide +kernel
theorem sourceP366L9452S13O0 : source (366,9452,13,0) = some P366L9452S13O0.box := by decide +kernel
theorem sourceP366L9452S14O0 : source (366,9452,14,0) = some P366L9452S14O0.box := by decide +kernel
theorem sourceP366L9464S0O0 : source (366,9464,0,0) = some P366L9464S0O0.box := by decide +kernel
theorem sourceP366L9464S1O0 : source (366,9464,1,0) = some P366L9464S1O0.box := by decide +kernel
theorem sourceP366L9464S2O0 : source (366,9464,2,0) = some P366L9464S2O0.box := by decide +kernel
theorem sourceP366L9464S3O0 : source (366,9464,3,0) = some P366L9464S3O0.box := by decide +kernel
theorem sourceP366L9464S4O0 : source (366,9464,4,0) = some P366L9464S4O0.box := by decide +kernel
theorem sourceP366L9464S7O0 : source (366,9464,7,0) = some P366L9464S7O0.box := by decide +kernel
theorem sourceP366L9464S8O0 : source (366,9464,8,0) = some P366L9464S8O0.box := by decide +kernel
theorem sourceP366L9464S9O0 : source (366,9464,9,0) = some P366L9464S9O0.box := by decide +kernel
theorem sourceP366L9464S10O0 : source (366,9464,10,0) = some P366L9464S10O0.box := by decide +kernel
theorem sourceP366L9684S0O0 : source (366,9684,0,0) = some P366L9684S0O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (366,9452,9,0) ∨ k = (366,9452,10,0) ∨ k = (366,9452,11,0) ∨ k = (366,9452,12,0) ∨ k = (366,9452,13,0) ∨ k = (366,9452,14,0) ∨ k = (366,9464,0,0) ∨ k = (366,9464,1,0) ∨ k = (366,9464,2,0) ∨ k = (366,9464,3,0) ∨ k = (366,9464,4,0) ∨ k = (366,9464,7,0) ∨ k = (366,9464,8,0) ∨ k = (366,9464,9,0) ∨ k = (366,9464,10,0) ∨ k = (366,9684,0,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0366.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P366L9452S9O0.box = b := Option.some.inj (sourceP366L9452S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0009.rowP366L9452S9O0 p w inside
  · subst k
    have same : P366L9452S10O0.box = b := Option.some.inj (sourceP366L9452S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0009.rowP366L9452S10O0 p w inside
  · subst k
    have same : P366L9452S11O0.box = b := Option.some.inj (sourceP366L9452S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0009.rowP366L9452S11O0 p w inside
  · subst k
    have same : P366L9452S12O0.box = b := Option.some.inj (sourceP366L9452S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0009.rowP366L9452S12O0 p w inside
  · subst k
    have same : P366L9452S13O0.box = b := Option.some.inj (sourceP366L9452S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0009.rowP366L9452S13O0 p w inside
  · subst k
    have same : P366L9452S14O0.box = b := Option.some.inj (sourceP366L9452S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0009.rowP366L9452S14O0 p w inside
  · subst k
    have same : P366L9464S0O0.box = b := Option.some.inj (sourceP366L9464S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0009.rowP366L9464S0O0 p w inside
  · subst k
    have same : P366L9464S1O0.box = b := Option.some.inj (sourceP366L9464S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0009.rowP366L9464S1O0 p w inside
  · subst k
    have same : P366L9464S2O0.box = b := Option.some.inj (sourceP366L9464S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0009.rowP366L9464S2O0 p w inside
  · subst k
    have same : P366L9464S3O0.box = b := Option.some.inj (sourceP366L9464S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0009.rowP366L9464S3O0 p w inside
  · subst k
    have same : P366L9464S4O0.box = b := Option.some.inj (sourceP366L9464S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0009.rowP366L9464S4O0 p w inside
  · subst k
    have same : P366L9464S7O0.box = b := Option.some.inj (sourceP366L9464S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0009.rowP366L9464S7O0 p w inside
  · subst k
    have same : P366L9464S8O0.box = b := Option.some.inj (sourceP366L9464S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0009.rowP366L9464S8O0 p w inside
  · subst k
    have same : P366L9464S9O0.box = b := Option.some.inj (sourceP366L9464S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0009.rowP366L9464S9O0 p w inside
  · subst k
    have same : P366L9464S10O0.box = b := Option.some.inj (sourceP366L9464S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0009.rowP366L9464S10O0 p w inside
  · subst k
    have same : P366L9684S0O0.box = b := Option.some.inj (sourceP366L9684S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0009.rowP366L9684S0O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0366Block0009
