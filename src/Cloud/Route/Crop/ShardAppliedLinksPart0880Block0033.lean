import Cloud.Route.Crop.AppliedLinksPart0880Block0033
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0880Block0033
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((880,17932,1,0),P880L17932S1O0.box),((880,17949,0,0),P880L17949S0O0.box),((880,17949,1,0),P880L17949S1O0.box),((880,17949,2,0),P880L17949S2O0.box),((880,17949,3,0),P880L17949S3O0.box),((880,17949,4,0),P880L17949S4O0.box),((880,17949,5,0),P880L17949S5O0.box),((880,17949,6,0),P880L17949S6O0.box),((880,17949,7,0),P880L17949S7O0.box),((880,17978,1,0),P880L17978S1O0.box),((880,17978,2,0),P880L17978S2O0.box),((880,17978,5,0),P880L17978S5O0.box),((880,17978,6,0),P880L17978S6O0.box),((880,17978,7,0),P880L17978S7O0.box),((880,17978,8,0),P880L17978S8O0.box),((880,17978,9,0),P880L17978S9O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP880L17932S1O0 : source (880,17932,1,0) = some P880L17932S1O0.box := by decide +kernel
theorem sourceP880L17949S0O0 : source (880,17949,0,0) = some P880L17949S0O0.box := by decide +kernel
theorem sourceP880L17949S1O0 : source (880,17949,1,0) = some P880L17949S1O0.box := by decide +kernel
theorem sourceP880L17949S2O0 : source (880,17949,2,0) = some P880L17949S2O0.box := by decide +kernel
theorem sourceP880L17949S3O0 : source (880,17949,3,0) = some P880L17949S3O0.box := by decide +kernel
theorem sourceP880L17949S4O0 : source (880,17949,4,0) = some P880L17949S4O0.box := by decide +kernel
theorem sourceP880L17949S5O0 : source (880,17949,5,0) = some P880L17949S5O0.box := by decide +kernel
theorem sourceP880L17949S6O0 : source (880,17949,6,0) = some P880L17949S6O0.box := by decide +kernel
theorem sourceP880L17949S7O0 : source (880,17949,7,0) = some P880L17949S7O0.box := by decide +kernel
theorem sourceP880L17978S1O0 : source (880,17978,1,0) = some P880L17978S1O0.box := by decide +kernel
theorem sourceP880L17978S2O0 : source (880,17978,2,0) = some P880L17978S2O0.box := by decide +kernel
theorem sourceP880L17978S5O0 : source (880,17978,5,0) = some P880L17978S5O0.box := by decide +kernel
theorem sourceP880L17978S6O0 : source (880,17978,6,0) = some P880L17978S6O0.box := by decide +kernel
theorem sourceP880L17978S7O0 : source (880,17978,7,0) = some P880L17978S7O0.box := by decide +kernel
theorem sourceP880L17978S8O0 : source (880,17978,8,0) = some P880L17978S8O0.box := by decide +kernel
theorem sourceP880L17978S9O0 : source (880,17978,9,0) = some P880L17978S9O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (880,17932,1,0) ∨ k = (880,17949,0,0) ∨ k = (880,17949,1,0) ∨ k = (880,17949,2,0) ∨ k = (880,17949,3,0) ∨ k = (880,17949,4,0) ∨ k = (880,17949,5,0) ∨ k = (880,17949,6,0) ∨ k = (880,17949,7,0) ∨ k = (880,17978,1,0) ∨ k = (880,17978,2,0) ∨ k = (880,17978,5,0) ∨ k = (880,17978,6,0) ∨ k = (880,17978,7,0) ∨ k = (880,17978,8,0) ∨ k = (880,17978,9,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0880.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P880L17932S1O0.box = b := Option.some.inj (sourceP880L17932S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0033.rowP880L17932S1O0 p w inside
  · subst k
    have same : P880L17949S0O0.box = b := Option.some.inj (sourceP880L17949S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0033.rowP880L17949S0O0 p w inside
  · subst k
    have same : P880L17949S1O0.box = b := Option.some.inj (sourceP880L17949S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0033.rowP880L17949S1O0 p w inside
  · subst k
    have same : P880L17949S2O0.box = b := Option.some.inj (sourceP880L17949S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0033.rowP880L17949S2O0 p w inside
  · subst k
    have same : P880L17949S3O0.box = b := Option.some.inj (sourceP880L17949S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0033.rowP880L17949S3O0 p w inside
  · subst k
    have same : P880L17949S4O0.box = b := Option.some.inj (sourceP880L17949S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0033.rowP880L17949S4O0 p w inside
  · subst k
    have same : P880L17949S5O0.box = b := Option.some.inj (sourceP880L17949S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0033.rowP880L17949S5O0 p w inside
  · subst k
    have same : P880L17949S6O0.box = b := Option.some.inj (sourceP880L17949S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0033.rowP880L17949S6O0 p w inside
  · subst k
    have same : P880L17949S7O0.box = b := Option.some.inj (sourceP880L17949S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0033.rowP880L17949S7O0 p w inside
  · subst k
    have same : P880L17978S1O0.box = b := Option.some.inj (sourceP880L17978S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0033.rowP880L17978S1O0 p w inside
  · subst k
    have same : P880L17978S2O0.box = b := Option.some.inj (sourceP880L17978S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0033.rowP880L17978S2O0 p w inside
  · subst k
    have same : P880L17978S5O0.box = b := Option.some.inj (sourceP880L17978S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0033.rowP880L17978S5O0 p w inside
  · subst k
    have same : P880L17978S6O0.box = b := Option.some.inj (sourceP880L17978S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0033.rowP880L17978S6O0 p w inside
  · subst k
    have same : P880L17978S7O0.box = b := Option.some.inj (sourceP880L17978S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0033.rowP880L17978S7O0 p w inside
  · subst k
    have same : P880L17978S8O0.box = b := Option.some.inj (sourceP880L17978S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0033.rowP880L17978S8O0 p w inside
  · subst k
    have same : P880L17978S9O0.box = b := Option.some.inj (sourceP880L17978S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0033.rowP880L17978S9O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0880Block0033
