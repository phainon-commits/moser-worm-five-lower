import Cloud.Route.Crop.AppliedLinksPart0366Block0012
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0366Block0012
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((366,9923,3,0),P366L9923S3O0.box),((366,9932,1,0),P366L9932S1O0.box),((366,9973,1,0),P366L9973S1O0.box),((366,10041,0,0),P366L10041S0O0.box),((366,10076,2,0),P366L10076S2O0.box),((366,10107,2,0),P366L10107S2O0.box),((366,10107,3,0),P366L10107S3O0.box),((366,10132,0,0),P366L10132S0O0.box),((366,10575,0,0),P366L10575S0O0.box),((366,10613,9,0),P366L10613S9O0.box),((366,10632,1,0),P366L10632S1O0.box),((366,10899,2,0),P366L10899S2O0.box),((366,11004,1,0),P366L11004S1O0.box),((366,11004,7,0),P366L11004S7O0.box),((366,11004,8,0),P366L11004S8O0.box),((366,11004,9,0),P366L11004S9O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP366L9923S3O0 : source (366,9923,3,0) = some P366L9923S3O0.box := by decide +kernel
theorem sourceP366L9932S1O0 : source (366,9932,1,0) = some P366L9932S1O0.box := by decide +kernel
theorem sourceP366L9973S1O0 : source (366,9973,1,0) = some P366L9973S1O0.box := by decide +kernel
theorem sourceP366L10041S0O0 : source (366,10041,0,0) = some P366L10041S0O0.box := by decide +kernel
theorem sourceP366L10076S2O0 : source (366,10076,2,0) = some P366L10076S2O0.box := by decide +kernel
theorem sourceP366L10107S2O0 : source (366,10107,2,0) = some P366L10107S2O0.box := by decide +kernel
theorem sourceP366L10107S3O0 : source (366,10107,3,0) = some P366L10107S3O0.box := by decide +kernel
theorem sourceP366L10132S0O0 : source (366,10132,0,0) = some P366L10132S0O0.box := by decide +kernel
theorem sourceP366L10575S0O0 : source (366,10575,0,0) = some P366L10575S0O0.box := by decide +kernel
theorem sourceP366L10613S9O0 : source (366,10613,9,0) = some P366L10613S9O0.box := by decide +kernel
theorem sourceP366L10632S1O0 : source (366,10632,1,0) = some P366L10632S1O0.box := by decide +kernel
theorem sourceP366L10899S2O0 : source (366,10899,2,0) = some P366L10899S2O0.box := by decide +kernel
theorem sourceP366L11004S1O0 : source (366,11004,1,0) = some P366L11004S1O0.box := by decide +kernel
theorem sourceP366L11004S7O0 : source (366,11004,7,0) = some P366L11004S7O0.box := by decide +kernel
theorem sourceP366L11004S8O0 : source (366,11004,8,0) = some P366L11004S8O0.box := by decide +kernel
theorem sourceP366L11004S9O0 : source (366,11004,9,0) = some P366L11004S9O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (366,9923,3,0) ∨ k = (366,9932,1,0) ∨ k = (366,9973,1,0) ∨ k = (366,10041,0,0) ∨ k = (366,10076,2,0) ∨ k = (366,10107,2,0) ∨ k = (366,10107,3,0) ∨ k = (366,10132,0,0) ∨ k = (366,10575,0,0) ∨ k = (366,10613,9,0) ∨ k = (366,10632,1,0) ∨ k = (366,10899,2,0) ∨ k = (366,11004,1,0) ∨ k = (366,11004,7,0) ∨ k = (366,11004,8,0) ∨ k = (366,11004,9,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0366.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P366L9923S3O0.box = b := Option.some.inj (sourceP366L9923S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0012.rowP366L9923S3O0 p w inside
  · subst k
    have same : P366L9932S1O0.box = b := Option.some.inj (sourceP366L9932S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0012.rowP366L9932S1O0 p w inside
  · subst k
    have same : P366L9973S1O0.box = b := Option.some.inj (sourceP366L9973S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0012.rowP366L9973S1O0 p w inside
  · subst k
    have same : P366L10041S0O0.box = b := Option.some.inj (sourceP366L10041S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0012.rowP366L10041S0O0 p w inside
  · subst k
    have same : P366L10076S2O0.box = b := Option.some.inj (sourceP366L10076S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0012.rowP366L10076S2O0 p w inside
  · subst k
    have same : P366L10107S2O0.box = b := Option.some.inj (sourceP366L10107S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0012.rowP366L10107S2O0 p w inside
  · subst k
    have same : P366L10107S3O0.box = b := Option.some.inj (sourceP366L10107S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0012.rowP366L10107S3O0 p w inside
  · subst k
    have same : P366L10132S0O0.box = b := Option.some.inj (sourceP366L10132S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0012.rowP366L10132S0O0 p w inside
  · subst k
    have same : P366L10575S0O0.box = b := Option.some.inj (sourceP366L10575S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0012.rowP366L10575S0O0 p w inside
  · subst k
    have same : P366L10613S9O0.box = b := Option.some.inj (sourceP366L10613S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0012.rowP366L10613S9O0 p w inside
  · subst k
    have same : P366L10632S1O0.box = b := Option.some.inj (sourceP366L10632S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0012.rowP366L10632S1O0 p w inside
  · subst k
    have same : P366L10899S2O0.box = b := Option.some.inj (sourceP366L10899S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0012.rowP366L10899S2O0 p w inside
  · subst k
    have same : P366L11004S1O0.box = b := Option.some.inj (sourceP366L11004S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0012.rowP366L11004S1O0 p w inside
  · subst k
    have same : P366L11004S7O0.box = b := Option.some.inj (sourceP366L11004S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0012.rowP366L11004S7O0 p w inside
  · subst k
    have same : P366L11004S8O0.box = b := Option.some.inj (sourceP366L11004S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0012.rowP366L11004S8O0 p w inside
  · subst k
    have same : P366L11004S9O0.box = b := Option.some.inj (sourceP366L11004S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0012.rowP366L11004S9O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0366Block0012
