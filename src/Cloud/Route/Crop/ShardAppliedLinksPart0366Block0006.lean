import Cloud.Route.Crop.AppliedLinksPart0366Block0006
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0366Block0006
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((366,6955,3,0),P366L6955S3O0.box),((366,7241,2,0),P366L7241S2O0.box),((366,7360,0,0),P366L7360S0O0.box),((366,7711,0,0),P366L7711S0O0.box),((366,7863,1,0),P366L7863S1O0.box),((366,7933,0,0),P366L7933S0O0.box),((366,7933,1,0),P366L7933S1O0.box),((366,8425,4,0),P366L8425S4O0.box),((366,8465,6,0),P366L8465S6O0.box),((366,8465,8,0),P366L8465S8O0.box),((366,8465,12,0),P366L8465S12O0.box),((366,8465,13,0),P366L8465S13O0.box),((366,8465,14,0),P366L8465S14O0.box),((366,8465,15,0),P366L8465S15O0.box),((366,8465,16,0),P366L8465S16O0.box),((366,8465,17,0),P366L8465S17O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP366L6955S3O0 : source (366,6955,3,0) = some P366L6955S3O0.box := by decide +kernel
theorem sourceP366L7241S2O0 : source (366,7241,2,0) = some P366L7241S2O0.box := by decide +kernel
theorem sourceP366L7360S0O0 : source (366,7360,0,0) = some P366L7360S0O0.box := by decide +kernel
theorem sourceP366L7711S0O0 : source (366,7711,0,0) = some P366L7711S0O0.box := by decide +kernel
theorem sourceP366L7863S1O0 : source (366,7863,1,0) = some P366L7863S1O0.box := by decide +kernel
theorem sourceP366L7933S0O0 : source (366,7933,0,0) = some P366L7933S0O0.box := by decide +kernel
theorem sourceP366L7933S1O0 : source (366,7933,1,0) = some P366L7933S1O0.box := by decide +kernel
theorem sourceP366L8425S4O0 : source (366,8425,4,0) = some P366L8425S4O0.box := by decide +kernel
theorem sourceP366L8465S6O0 : source (366,8465,6,0) = some P366L8465S6O0.box := by decide +kernel
theorem sourceP366L8465S8O0 : source (366,8465,8,0) = some P366L8465S8O0.box := by decide +kernel
theorem sourceP366L8465S12O0 : source (366,8465,12,0) = some P366L8465S12O0.box := by decide +kernel
theorem sourceP366L8465S13O0 : source (366,8465,13,0) = some P366L8465S13O0.box := by decide +kernel
theorem sourceP366L8465S14O0 : source (366,8465,14,0) = some P366L8465S14O0.box := by decide +kernel
theorem sourceP366L8465S15O0 : source (366,8465,15,0) = some P366L8465S15O0.box := by decide +kernel
theorem sourceP366L8465S16O0 : source (366,8465,16,0) = some P366L8465S16O0.box := by decide +kernel
theorem sourceP366L8465S17O0 : source (366,8465,17,0) = some P366L8465S17O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (366,6955,3,0) ∨ k = (366,7241,2,0) ∨ k = (366,7360,0,0) ∨ k = (366,7711,0,0) ∨ k = (366,7863,1,0) ∨ k = (366,7933,0,0) ∨ k = (366,7933,1,0) ∨ k = (366,8425,4,0) ∨ k = (366,8465,6,0) ∨ k = (366,8465,8,0) ∨ k = (366,8465,12,0) ∨ k = (366,8465,13,0) ∨ k = (366,8465,14,0) ∨ k = (366,8465,15,0) ∨ k = (366,8465,16,0) ∨ k = (366,8465,17,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0366.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P366L6955S3O0.box = b := Option.some.inj (sourceP366L6955S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0006.rowP366L6955S3O0 p w inside
  · subst k
    have same : P366L7241S2O0.box = b := Option.some.inj (sourceP366L7241S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0006.rowP366L7241S2O0 p w inside
  · subst k
    have same : P366L7360S0O0.box = b := Option.some.inj (sourceP366L7360S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0006.rowP366L7360S0O0 p w inside
  · subst k
    have same : P366L7711S0O0.box = b := Option.some.inj (sourceP366L7711S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0006.rowP366L7711S0O0 p w inside
  · subst k
    have same : P366L7863S1O0.box = b := Option.some.inj (sourceP366L7863S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0006.rowP366L7863S1O0 p w inside
  · subst k
    have same : P366L7933S0O0.box = b := Option.some.inj (sourceP366L7933S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0006.rowP366L7933S0O0 p w inside
  · subst k
    have same : P366L7933S1O0.box = b := Option.some.inj (sourceP366L7933S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0006.rowP366L7933S1O0 p w inside
  · subst k
    have same : P366L8425S4O0.box = b := Option.some.inj (sourceP366L8425S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0006.rowP366L8425S4O0 p w inside
  · subst k
    have same : P366L8465S6O0.box = b := Option.some.inj (sourceP366L8465S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0006.rowP366L8465S6O0 p w inside
  · subst k
    have same : P366L8465S8O0.box = b := Option.some.inj (sourceP366L8465S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0006.rowP366L8465S8O0 p w inside
  · subst k
    have same : P366L8465S12O0.box = b := Option.some.inj (sourceP366L8465S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0006.rowP366L8465S12O0 p w inside
  · subst k
    have same : P366L8465S13O0.box = b := Option.some.inj (sourceP366L8465S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0006.rowP366L8465S13O0 p w inside
  · subst k
    have same : P366L8465S14O0.box = b := Option.some.inj (sourceP366L8465S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0006.rowP366L8465S14O0 p w inside
  · subst k
    have same : P366L8465S15O0.box = b := Option.some.inj (sourceP366L8465S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0006.rowP366L8465S15O0 p w inside
  · subst k
    have same : P366L8465S16O0.box = b := Option.some.inj (sourceP366L8465S16O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0006.rowP366L8465S16O0 p w inside
  · subst k
    have same : P366L8465S17O0.box = b := Option.some.inj (sourceP366L8465S17O0.symm.trans found)
    subst b
    exact AppliedLinksPart0366Block0006.rowP366L8465S17O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0366Block0006
