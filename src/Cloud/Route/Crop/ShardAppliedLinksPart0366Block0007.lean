import Cloud.Route.Crop.AppliedLinksPart0366Block0007
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0366Block0007
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((366,8465,19,0),P366L8465S19O0.box),((366,8465,21,0),P366L8465S21O0.box),((366,8465,23,0),P366L8465S23O0.box),((366,8465,25,0),P366L8465S25O0.box),((366,8465,26,0),P366L8465S26O0.box),((366,8471,2,0),P366L8471S2O0.box),((366,8603,0,0),P366L8603S0O0.box),((366,8603,1,0),P366L8603S1O0.box),((366,8772,0,0),P366L8772S0O0.box),((366,8772,1,0),P366L8772S1O0.box),((366,8772,2,0),P366L8772S2O0.box),((366,8772,3,0),P366L8772S3O0.box),((366,8772,4,0),P366L8772S4O0.box),((366,8772,6,0),P366L8772S6O0.box),((366,8869,2,0),P366L8869S2O0.box),((366,8906,2,0),P366L8906S2O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP366L8465S19O0 : source (366,8465,19,0) = some P366L8465S19O0.box := by decide +kernel
theorem sourceP366L8465S21O0 : source (366,8465,21,0) = some P366L8465S21O0.box := by decide +kernel
theorem sourceP366L8465S23O0 : source (366,8465,23,0) = some P366L8465S23O0.box := by decide +kernel
theorem sourceP366L8465S25O0 : source (366,8465,25,0) = some P366L8465S25O0.box := by decide +kernel
theorem sourceP366L8465S26O0 : source (366,8465,26,0) = some P366L8465S26O0.box := by decide +kernel
theorem sourceP366L8471S2O0 : source (366,8471,2,0) = some P366L8471S2O0.box := by decide +kernel
theorem sourceP366L8603S0O0 : source (366,8603,0,0) = some P366L8603S0O0.box := by decide +kernel
theorem sourceP366L8603S1O0 : source (366,8603,1,0) = some P366L8603S1O0.box := by decide +kernel
theorem sourceP366L8772S0O0 : source (366,8772,0,0) = some P366L8772S0O0.box := by decide +kernel
theorem sourceP366L8772S1O0 : source (366,8772,1,0) = some P366L8772S1O0.box := by decide +kernel
theorem sourceP366L8772S2O0 : source (366,8772,2,0) = some P366L8772S2O0.box := by decide +kernel
theorem sourceP366L8772S3O0 : source (366,8772,3,0) = some P366L8772S3O0.box := by decide +kernel
theorem sourceP366L8772S4O0 : source (366,8772,4,0) = some P366L8772S4O0.box := by decide +kernel
theorem sourceP366L8772S6O0 : source (366,8772,6,0) = some P366L8772S6O0.box := by decide +kernel
theorem sourceP366L8869S2O0 : source (366,8869,2,0) = some P366L8869S2O0.box := by decide +kernel
theorem sourceP366L8906S2O0 : source (366,8906,2,0) = some P366L8906S2O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (366,8465,19,0) ∨ k = (366,8465,21,0) ∨ k = (366,8465,23,0) ∨ k = (366,8465,25,0) ∨ k = (366,8465,26,0) ∨ k = (366,8471,2,0) ∨ k = (366,8603,0,0) ∨ k = (366,8603,1,0) ∨ k = (366,8772,0,0) ∨ k = (366,8772,1,0) ∨ k = (366,8772,2,0) ∨ k = (366,8772,3,0) ∨ k = (366,8772,4,0) ∨ k = (366,8772,6,0) ∨ k = (366,8869,2,0) ∨ k = (366,8906,2,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0366.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P366L8465S19O0.box = b := Option.some.inj (sourceP366L8465S19O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0007.rowP366L8465S19O0 p w inside
  · subst k
    have same : P366L8465S21O0.box = b := Option.some.inj (sourceP366L8465S21O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0007.rowP366L8465S21O0 p w inside
  · subst k
    have same : P366L8465S23O0.box = b := Option.some.inj (sourceP366L8465S23O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0007.rowP366L8465S23O0 p w inside
  · subst k
    have same : P366L8465S25O0.box = b := Option.some.inj (sourceP366L8465S25O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0007.rowP366L8465S25O0 p w inside
  · subst k
    have same : P366L8465S26O0.box = b := Option.some.inj (sourceP366L8465S26O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0007.rowP366L8465S26O0 p w inside
  · subst k
    have same : P366L8471S2O0.box = b := Option.some.inj (sourceP366L8471S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0007.rowP366L8471S2O0 p w inside
  · subst k
    have same : P366L8603S0O0.box = b := Option.some.inj (sourceP366L8603S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0007.rowP366L8603S0O0 p w inside
  · subst k
    have same : P366L8603S1O0.box = b := Option.some.inj (sourceP366L8603S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0007.rowP366L8603S1O0 p w inside
  · subst k
    have same : P366L8772S0O0.box = b := Option.some.inj (sourceP366L8772S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0007.rowP366L8772S0O0 p w inside
  · subst k
    have same : P366L8772S1O0.box = b := Option.some.inj (sourceP366L8772S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0007.rowP366L8772S1O0 p w inside
  · subst k
    have same : P366L8772S2O0.box = b := Option.some.inj (sourceP366L8772S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0007.rowP366L8772S2O0 p w inside
  · subst k
    have same : P366L8772S3O0.box = b := Option.some.inj (sourceP366L8772S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0007.rowP366L8772S3O0 p w inside
  · subst k
    have same : P366L8772S4O0.box = b := Option.some.inj (sourceP366L8772S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0007.rowP366L8772S4O0 p w inside
  · subst k
    have same : P366L8772S6O0.box = b := Option.some.inj (sourceP366L8772S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0007.rowP366L8772S6O0 p w inside
  · subst k
    have same : P366L8869S2O0.box = b := Option.some.inj (sourceP366L8869S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0007.rowP366L8869S2O0 p w inside
  · subst k
    have same : P366L8906S2O0.box = b := Option.some.inj (sourceP366L8906S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0007.rowP366L8906S2O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0366Block0007
