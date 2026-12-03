import Cloud.Route.Crop.AppliedLinksPart0880Block0013
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0880Block0013
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((880,11761,7,0),P880L11761S7O0.box),((880,11761,8,0),P880L11761S8O0.box),((880,11761,9,0),P880L11761S9O0.box),((880,11765,0,0),P880L11765S0O0.box),((880,11765,2,0),P880L11765S2O0.box),((880,11765,3,0),P880L11765S3O0.box),((880,11765,5,0),P880L11765S5O0.box),((880,11765,6,0),P880L11765S6O0.box),((880,11766,2,0),P880L11766S2O0.box),((880,11766,3,0),P880L11766S3O0.box),((880,11766,4,0),P880L11766S4O0.box),((880,11766,5,0),P880L11766S5O0.box),((880,11766,8,0),P880L11766S8O0.box),((880,11766,10,0),P880L11766S10O0.box),((880,11766,11,0),P880L11766S11O0.box),((880,11766,13,0),P880L11766S13O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP880L11761S7O0 : source (880,11761,7,0) = some P880L11761S7O0.box := by decide +kernel
theorem sourceP880L11761S8O0 : source (880,11761,8,0) = some P880L11761S8O0.box := by decide +kernel
theorem sourceP880L11761S9O0 : source (880,11761,9,0) = some P880L11761S9O0.box := by decide +kernel
theorem sourceP880L11765S0O0 : source (880,11765,0,0) = some P880L11765S0O0.box := by decide +kernel
theorem sourceP880L11765S2O0 : source (880,11765,2,0) = some P880L11765S2O0.box := by decide +kernel
theorem sourceP880L11765S3O0 : source (880,11765,3,0) = some P880L11765S3O0.box := by decide +kernel
theorem sourceP880L11765S5O0 : source (880,11765,5,0) = some P880L11765S5O0.box := by decide +kernel
theorem sourceP880L11765S6O0 : source (880,11765,6,0) = some P880L11765S6O0.box := by decide +kernel
theorem sourceP880L11766S2O0 : source (880,11766,2,0) = some P880L11766S2O0.box := by decide +kernel
theorem sourceP880L11766S3O0 : source (880,11766,3,0) = some P880L11766S3O0.box := by decide +kernel
theorem sourceP880L11766S4O0 : source (880,11766,4,0) = some P880L11766S4O0.box := by decide +kernel
theorem sourceP880L11766S5O0 : source (880,11766,5,0) = some P880L11766S5O0.box := by decide +kernel
theorem sourceP880L11766S8O0 : source (880,11766,8,0) = some P880L11766S8O0.box := by decide +kernel
theorem sourceP880L11766S10O0 : source (880,11766,10,0) = some P880L11766S10O0.box := by decide +kernel
theorem sourceP880L11766S11O0 : source (880,11766,11,0) = some P880L11766S11O0.box := by decide +kernel
theorem sourceP880L11766S13O0 : source (880,11766,13,0) = some P880L11766S13O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (880,11761,7,0) ∨ k = (880,11761,8,0) ∨ k = (880,11761,9,0) ∨ k = (880,11765,0,0) ∨ k = (880,11765,2,0) ∨ k = (880,11765,3,0) ∨ k = (880,11765,5,0) ∨ k = (880,11765,6,0) ∨ k = (880,11766,2,0) ∨ k = (880,11766,3,0) ∨ k = (880,11766,4,0) ∨ k = (880,11766,5,0) ∨ k = (880,11766,8,0) ∨ k = (880,11766,10,0) ∨ k = (880,11766,11,0) ∨ k = (880,11766,13,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0880.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P880L11761S7O0.box = b := Option.some.inj (sourceP880L11761S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0013.rowP880L11761S7O0 p w inside
  · subst k
    have same : P880L11761S8O0.box = b := Option.some.inj (sourceP880L11761S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0013.rowP880L11761S8O0 p w inside
  · subst k
    have same : P880L11761S9O0.box = b := Option.some.inj (sourceP880L11761S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0013.rowP880L11761S9O0 p w inside
  · subst k
    have same : P880L11765S0O0.box = b := Option.some.inj (sourceP880L11765S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0013.rowP880L11765S0O0 p w inside
  · subst k
    have same : P880L11765S2O0.box = b := Option.some.inj (sourceP880L11765S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0013.rowP880L11765S2O0 p w inside
  · subst k
    have same : P880L11765S3O0.box = b := Option.some.inj (sourceP880L11765S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0013.rowP880L11765S3O0 p w inside
  · subst k
    have same : P880L11765S5O0.box = b := Option.some.inj (sourceP880L11765S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0013.rowP880L11765S5O0 p w inside
  · subst k
    have same : P880L11765S6O0.box = b := Option.some.inj (sourceP880L11765S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0013.rowP880L11765S6O0 p w inside
  · subst k
    have same : P880L11766S2O0.box = b := Option.some.inj (sourceP880L11766S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0013.rowP880L11766S2O0 p w inside
  · subst k
    have same : P880L11766S3O0.box = b := Option.some.inj (sourceP880L11766S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0013.rowP880L11766S3O0 p w inside
  · subst k
    have same : P880L11766S4O0.box = b := Option.some.inj (sourceP880L11766S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0013.rowP880L11766S4O0 p w inside
  · subst k
    have same : P880L11766S5O0.box = b := Option.some.inj (sourceP880L11766S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0013.rowP880L11766S5O0 p w inside
  · subst k
    have same : P880L11766S8O0.box = b := Option.some.inj (sourceP880L11766S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0013.rowP880L11766S8O0 p w inside
  · subst k
    have same : P880L11766S10O0.box = b := Option.some.inj (sourceP880L11766S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0013.rowP880L11766S10O0 p w inside
  · subst k
    have same : P880L11766S11O0.box = b := Option.some.inj (sourceP880L11766S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0013.rowP880L11766S11O0 p w inside
  · subst k
    have same : P880L11766S13O0.box = b := Option.some.inj (sourceP880L11766S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0013.rowP880L11766S13O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0880Block0013
