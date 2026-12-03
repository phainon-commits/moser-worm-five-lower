import Cloud.Route.Crop.AppliedLinksPart0641Block0000
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0641Block0000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((641,163,0,0),P641L163S0O0.box),((641,163,1,0),P641L163S1O0.box),((641,163,2,0),P641L163S2O0.box),((641,163,3,0),P641L163S3O0.box),((641,163,4,0),P641L163S4O0.box),((641,163,5,0),P641L163S5O0.box),((641,163,6,0),P641L163S6O0.box),((641,163,7,0),P641L163S7O0.box),((641,163,8,0),P641L163S8O0.box),((641,507,0,0),P641L507S0O0.box),((641,567,0,0),P641L567S0O0.box),((641,567,1,0),P641L567S1O0.box),((641,813,0,0),P641L813S0O0.box),((641,1039,0,0),P641L1039S0O0.box),((641,1039,1,0),P641L1039S1O0.box),((641,1039,2,0),P641L1039S2O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP641L163S0O0 : source (641,163,0,0) = some P641L163S0O0.box := by decide +kernel
theorem sourceP641L163S1O0 : source (641,163,1,0) = some P641L163S1O0.box := by decide +kernel
theorem sourceP641L163S2O0 : source (641,163,2,0) = some P641L163S2O0.box := by decide +kernel
theorem sourceP641L163S3O0 : source (641,163,3,0) = some P641L163S3O0.box := by decide +kernel
theorem sourceP641L163S4O0 : source (641,163,4,0) = some P641L163S4O0.box := by decide +kernel
theorem sourceP641L163S5O0 : source (641,163,5,0) = some P641L163S5O0.box := by decide +kernel
theorem sourceP641L163S6O0 : source (641,163,6,0) = some P641L163S6O0.box := by decide +kernel
theorem sourceP641L163S7O0 : source (641,163,7,0) = some P641L163S7O0.box := by decide +kernel
theorem sourceP641L163S8O0 : source (641,163,8,0) = some P641L163S8O0.box := by decide +kernel
theorem sourceP641L507S0O0 : source (641,507,0,0) = some P641L507S0O0.box := by decide +kernel
theorem sourceP641L567S0O0 : source (641,567,0,0) = some P641L567S0O0.box := by decide +kernel
theorem sourceP641L567S1O0 : source (641,567,1,0) = some P641L567S1O0.box := by decide +kernel
theorem sourceP641L813S0O0 : source (641,813,0,0) = some P641L813S0O0.box := by decide +kernel
theorem sourceP641L1039S0O0 : source (641,1039,0,0) = some P641L1039S0O0.box := by decide +kernel
theorem sourceP641L1039S1O0 : source (641,1039,1,0) = some P641L1039S1O0.box := by decide +kernel
theorem sourceP641L1039S2O0 : source (641,1039,2,0) = some P641L1039S2O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (641,163,0,0) ∨ k = (641,163,1,0) ∨ k = (641,163,2,0) ∨ k = (641,163,3,0) ∨ k = (641,163,4,0) ∨ k = (641,163,5,0) ∨ k = (641,163,6,0) ∨ k = (641,163,7,0) ∨ k = (641,163,8,0) ∨ k = (641,507,0,0) ∨ k = (641,567,0,0) ∨ k = (641,567,1,0) ∨ k = (641,813,0,0) ∨ k = (641,1039,0,0) ∨ k = (641,1039,1,0) ∨ k = (641,1039,2,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0641.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P641L163S0O0.box = b := Option.some.inj (sourceP641L163S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0641Block0000.rowP641L163S0O0 p w inside
  · subst k
    have same : P641L163S1O0.box = b := Option.some.inj (sourceP641L163S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0641Block0000.rowP641L163S1O0 p w inside
  · subst k
    have same : P641L163S2O0.box = b := Option.some.inj (sourceP641L163S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0641Block0000.rowP641L163S2O0 p w inside
  · subst k
    have same : P641L163S3O0.box = b := Option.some.inj (sourceP641L163S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0641Block0000.rowP641L163S3O0 p w inside
  · subst k
    have same : P641L163S4O0.box = b := Option.some.inj (sourceP641L163S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0641Block0000.rowP641L163S4O0 p w inside
  · subst k
    have same : P641L163S5O0.box = b := Option.some.inj (sourceP641L163S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0641Block0000.rowP641L163S5O0 p w inside
  · subst k
    have same : P641L163S6O0.box = b := Option.some.inj (sourceP641L163S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0641Block0000.rowP641L163S6O0 p w inside
  · subst k
    have same : P641L163S7O0.box = b := Option.some.inj (sourceP641L163S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0641Block0000.rowP641L163S7O0 p w inside
  · subst k
    have same : P641L163S8O0.box = b := Option.some.inj (sourceP641L163S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0641Block0000.rowP641L163S8O0 p w inside
  · subst k
    have same : P641L507S0O0.box = b := Option.some.inj (sourceP641L507S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0641Block0000.rowP641L507S0O0 p w inside
  · subst k
    have same : P641L567S0O0.box = b := Option.some.inj (sourceP641L567S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0641Block0000.rowP641L567S0O0 p w inside
  · subst k
    have same : P641L567S1O0.box = b := Option.some.inj (sourceP641L567S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0641Block0000.rowP641L567S1O0 p w inside
  · subst k
    have same : P641L813S0O0.box = b := Option.some.inj (sourceP641L813S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0641Block0000.rowP641L813S0O0 p w inside
  · subst k
    have same : P641L1039S0O0.box = b := Option.some.inj (sourceP641L1039S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0641Block0000.rowP641L1039S0O0 p w inside
  · subst k
    have same : P641L1039S1O0.box = b := Option.some.inj (sourceP641L1039S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0641Block0000.rowP641L1039S1O0 p w inside
  · subst k
    have same : P641L1039S2O0.box = b := Option.some.inj (sourceP641L1039S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0641Block0000.rowP641L1039S2O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0641Block0000
