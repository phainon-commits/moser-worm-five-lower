import Cloud.Route.Crop.AppliedLinksPart0371Block0000
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0371Block0000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((371,311,0,0),P371L311S0O0.box),((371,311,1,0),P371L311S1O0.box),((371,313,0,0),P371L313S0O0.box),((371,313,3,0),P371L313S3O0.box),((371,313,4,0),P371L313S4O0.box),((371,313,5,0),P371L313S5O0.box),((371,313,6,0),P371L313S6O0.box),((371,313,7,0),P371L313S7O0.box),((371,417,0,0),P371L417S0O0.box),((371,417,1,0),P371L417S1O0.box),((371,508,0,0),P371L508S0O0.box),((371,508,1,0),P371L508S1O0.box),((371,508,2,0),P371L508S2O0.box),((371,508,3,0),P371L508S3O0.box),((371,508,4,0),P371L508S4O0.box),((371,508,5,0),P371L508S5O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP371L311S0O0 : source (371,311,0,0) = some P371L311S0O0.box := by decide +kernel
theorem sourceP371L311S1O0 : source (371,311,1,0) = some P371L311S1O0.box := by decide +kernel
theorem sourceP371L313S0O0 : source (371,313,0,0) = some P371L313S0O0.box := by decide +kernel
theorem sourceP371L313S3O0 : source (371,313,3,0) = some P371L313S3O0.box := by decide +kernel
theorem sourceP371L313S4O0 : source (371,313,4,0) = some P371L313S4O0.box := by decide +kernel
theorem sourceP371L313S5O0 : source (371,313,5,0) = some P371L313S5O0.box := by decide +kernel
theorem sourceP371L313S6O0 : source (371,313,6,0) = some P371L313S6O0.box := by decide +kernel
theorem sourceP371L313S7O0 : source (371,313,7,0) = some P371L313S7O0.box := by decide +kernel
theorem sourceP371L417S0O0 : source (371,417,0,0) = some P371L417S0O0.box := by decide +kernel
theorem sourceP371L417S1O0 : source (371,417,1,0) = some P371L417S1O0.box := by decide +kernel
theorem sourceP371L508S0O0 : source (371,508,0,0) = some P371L508S0O0.box := by decide +kernel
theorem sourceP371L508S1O0 : source (371,508,1,0) = some P371L508S1O0.box := by decide +kernel
theorem sourceP371L508S2O0 : source (371,508,2,0) = some P371L508S2O0.box := by decide +kernel
theorem sourceP371L508S3O0 : source (371,508,3,0) = some P371L508S3O0.box := by decide +kernel
theorem sourceP371L508S4O0 : source (371,508,4,0) = some P371L508S4O0.box := by decide +kernel
theorem sourceP371L508S5O0 : source (371,508,5,0) = some P371L508S5O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (371,311,0,0) ∨ k = (371,311,1,0) ∨ k = (371,313,0,0) ∨ k = (371,313,3,0) ∨ k = (371,313,4,0) ∨ k = (371,313,5,0) ∨ k = (371,313,6,0) ∨ k = (371,313,7,0) ∨ k = (371,417,0,0) ∨ k = (371,417,1,0) ∨ k = (371,508,0,0) ∨ k = (371,508,1,0) ∨ k = (371,508,2,0) ∨ k = (371,508,3,0) ∨ k = (371,508,4,0) ∨ k = (371,508,5,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0371.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P371L311S0O0.box = b := Option.some.inj (sourceP371L311S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0371Block0000.rowP371L311S0O0 p w inside
  · subst k
    have same : P371L311S1O0.box = b := Option.some.inj (sourceP371L311S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0371Block0000.rowP371L311S1O0 p w inside
  · subst k
    have same : P371L313S0O0.box = b := Option.some.inj (sourceP371L313S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0371Block0000.rowP371L313S0O0 p w inside
  · subst k
    have same : P371L313S3O0.box = b := Option.some.inj (sourceP371L313S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0371Block0000.rowP371L313S3O0 p w inside
  · subst k
    have same : P371L313S4O0.box = b := Option.some.inj (sourceP371L313S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0371Block0000.rowP371L313S4O0 p w inside
  · subst k
    have same : P371L313S5O0.box = b := Option.some.inj (sourceP371L313S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0371Block0000.rowP371L313S5O0 p w inside
  · subst k
    have same : P371L313S6O0.box = b := Option.some.inj (sourceP371L313S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0371Block0000.rowP371L313S6O0 p w inside
  · subst k
    have same : P371L313S7O0.box = b := Option.some.inj (sourceP371L313S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0371Block0000.rowP371L313S7O0 p w inside
  · subst k
    have same : P371L417S0O0.box = b := Option.some.inj (sourceP371L417S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0371Block0000.rowP371L417S0O0 p w inside
  · subst k
    have same : P371L417S1O0.box = b := Option.some.inj (sourceP371L417S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0371Block0000.rowP371L417S1O0 p w inside
  · subst k
    have same : P371L508S0O0.box = b := Option.some.inj (sourceP371L508S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0371Block0000.rowP371L508S0O0 p w inside
  · subst k
    have same : P371L508S1O0.box = b := Option.some.inj (sourceP371L508S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0371Block0000.rowP371L508S1O0 p w inside
  · subst k
    have same : P371L508S2O0.box = b := Option.some.inj (sourceP371L508S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0371Block0000.rowP371L508S2O0 p w inside
  · subst k
    have same : P371L508S3O0.box = b := Option.some.inj (sourceP371L508S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0371Block0000.rowP371L508S3O0 p w inside
  · subst k
    have same : P371L508S4O0.box = b := Option.some.inj (sourceP371L508S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0371Block0000.rowP371L508S4O0 p w inside
  · subst k
    have same : P371L508S5O0.box = b := Option.some.inj (sourceP371L508S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0371Block0000.rowP371L508S5O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0371Block0000
