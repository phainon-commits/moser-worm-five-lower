import Cloud.Route.Crop.AppliedLinksPart0880Block0012
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0880Block0012
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((880,11730,4,0),P880L11730S4O0.box),((880,11730,5,0),P880L11730S5O0.box),((880,11735,0,0),P880L11735S0O0.box),((880,11737,3,0),P880L11737S3O0.box),((880,11737,7,0),P880L11737S7O0.box),((880,11751,13,0),P880L11751S13O0.box),((880,11758,5,0),P880L11758S5O0.box),((880,11758,13,0),P880L11758S13O0.box),((880,11760,0,0),P880L11760S0O0.box),((880,11760,6,0),P880L11760S6O0.box),((880,11761,1,0),P880L11761S1O0.box),((880,11761,2,0),P880L11761S2O0.box),((880,11761,3,0),P880L11761S3O0.box),((880,11761,4,0),P880L11761S4O0.box),((880,11761,5,0),P880L11761S5O0.box),((880,11761,6,0),P880L11761S6O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP880L11730S4O0 : source (880,11730,4,0) = some P880L11730S4O0.box := by decide +kernel
theorem sourceP880L11730S5O0 : source (880,11730,5,0) = some P880L11730S5O0.box := by decide +kernel
theorem sourceP880L11735S0O0 : source (880,11735,0,0) = some P880L11735S0O0.box := by decide +kernel
theorem sourceP880L11737S3O0 : source (880,11737,3,0) = some P880L11737S3O0.box := by decide +kernel
theorem sourceP880L11737S7O0 : source (880,11737,7,0) = some P880L11737S7O0.box := by decide +kernel
theorem sourceP880L11751S13O0 : source (880,11751,13,0) = some P880L11751S13O0.box := by decide +kernel
theorem sourceP880L11758S5O0 : source (880,11758,5,0) = some P880L11758S5O0.box := by decide +kernel
theorem sourceP880L11758S13O0 : source (880,11758,13,0) = some P880L11758S13O0.box := by decide +kernel
theorem sourceP880L11760S0O0 : source (880,11760,0,0) = some P880L11760S0O0.box := by decide +kernel
theorem sourceP880L11760S6O0 : source (880,11760,6,0) = some P880L11760S6O0.box := by decide +kernel
theorem sourceP880L11761S1O0 : source (880,11761,1,0) = some P880L11761S1O0.box := by decide +kernel
theorem sourceP880L11761S2O0 : source (880,11761,2,0) = some P880L11761S2O0.box := by decide +kernel
theorem sourceP880L11761S3O0 : source (880,11761,3,0) = some P880L11761S3O0.box := by decide +kernel
theorem sourceP880L11761S4O0 : source (880,11761,4,0) = some P880L11761S4O0.box := by decide +kernel
theorem sourceP880L11761S5O0 : source (880,11761,5,0) = some P880L11761S5O0.box := by decide +kernel
theorem sourceP880L11761S6O0 : source (880,11761,6,0) = some P880L11761S6O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (880,11730,4,0) ∨ k = (880,11730,5,0) ∨ k = (880,11735,0,0) ∨ k = (880,11737,3,0) ∨ k = (880,11737,7,0) ∨ k = (880,11751,13,0) ∨ k = (880,11758,5,0) ∨ k = (880,11758,13,0) ∨ k = (880,11760,0,0) ∨ k = (880,11760,6,0) ∨ k = (880,11761,1,0) ∨ k = (880,11761,2,0) ∨ k = (880,11761,3,0) ∨ k = (880,11761,4,0) ∨ k = (880,11761,5,0) ∨ k = (880,11761,6,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0880.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P880L11730S4O0.box = b := Option.some.inj (sourceP880L11730S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0012.rowP880L11730S4O0 p w inside
  · subst k
    have same : P880L11730S5O0.box = b := Option.some.inj (sourceP880L11730S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0012.rowP880L11730S5O0 p w inside
  · subst k
    have same : P880L11735S0O0.box = b := Option.some.inj (sourceP880L11735S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0012.rowP880L11735S0O0 p w inside
  · subst k
    have same : P880L11737S3O0.box = b := Option.some.inj (sourceP880L11737S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0012.rowP880L11737S3O0 p w inside
  · subst k
    have same : P880L11737S7O0.box = b := Option.some.inj (sourceP880L11737S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0012.rowP880L11737S7O0 p w inside
  · subst k
    have same : P880L11751S13O0.box = b := Option.some.inj (sourceP880L11751S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0012.rowP880L11751S13O0 p w inside
  · subst k
    have same : P880L11758S5O0.box = b := Option.some.inj (sourceP880L11758S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0012.rowP880L11758S5O0 p w inside
  · subst k
    have same : P880L11758S13O0.box = b := Option.some.inj (sourceP880L11758S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0012.rowP880L11758S13O0 p w inside
  · subst k
    have same : P880L11760S0O0.box = b := Option.some.inj (sourceP880L11760S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0012.rowP880L11760S0O0 p w inside
  · subst k
    have same : P880L11760S6O0.box = b := Option.some.inj (sourceP880L11760S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0012.rowP880L11760S6O0 p w inside
  · subst k
    have same : P880L11761S1O0.box = b := Option.some.inj (sourceP880L11761S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0012.rowP880L11761S1O0 p w inside
  · subst k
    have same : P880L11761S2O0.box = b := Option.some.inj (sourceP880L11761S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0012.rowP880L11761S2O0 p w inside
  · subst k
    have same : P880L11761S3O0.box = b := Option.some.inj (sourceP880L11761S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0012.rowP880L11761S3O0 p w inside
  · subst k
    have same : P880L11761S4O0.box = b := Option.some.inj (sourceP880L11761S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0012.rowP880L11761S4O0 p w inside
  · subst k
    have same : P880L11761S5O0.box = b := Option.some.inj (sourceP880L11761S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0012.rowP880L11761S5O0 p w inside
  · subst k
    have same : P880L11761S6O0.box = b := Option.some.inj (sourceP880L11761S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0012.rowP880L11761S6O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0880Block0012
