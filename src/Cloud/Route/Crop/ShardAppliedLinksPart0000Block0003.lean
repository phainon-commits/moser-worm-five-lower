import Cloud.Route.Crop.AppliedLinksPart0000Block0003
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0000Block0003
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((0,2737,0,0),P0L2737S0O0.box),((0,2737,1,0),P0L2737S1O0.box),((0,2737,2,0),P0L2737S2O0.box),((0,2770,0,0),P0L2770S0O0.box),((0,2770,1,0),P0L2770S1O0.box),((0,2770,2,0),P0L2770S2O0.box),((0,2770,3,0),P0L2770S3O0.box),((0,2773,0,0),P0L2773S0O0.box),((0,4555,0,0),P0L4555S0O0.box),((0,4555,4,0),P0L4555S4O0.box),((0,4620,0,0),P0L4620S0O0.box),((0,4620,1,0),P0L4620S1O0.box),((0,4620,2,0),P0L4620S2O0.box),((0,4620,3,0),P0L4620S3O0.box),((0,4620,4,0),P0L4620S4O0.box),((0,4620,5,0),P0L4620S5O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP0L2737S0O0 : source (0,2737,0,0) = some P0L2737S0O0.box := by decide +kernel
theorem sourceP0L2737S1O0 : source (0,2737,1,0) = some P0L2737S1O0.box := by decide +kernel
theorem sourceP0L2737S2O0 : source (0,2737,2,0) = some P0L2737S2O0.box := by decide +kernel
theorem sourceP0L2770S0O0 : source (0,2770,0,0) = some P0L2770S0O0.box := by decide +kernel
theorem sourceP0L2770S1O0 : source (0,2770,1,0) = some P0L2770S1O0.box := by decide +kernel
theorem sourceP0L2770S2O0 : source (0,2770,2,0) = some P0L2770S2O0.box := by decide +kernel
theorem sourceP0L2770S3O0 : source (0,2770,3,0) = some P0L2770S3O0.box := by decide +kernel
theorem sourceP0L2773S0O0 : source (0,2773,0,0) = some P0L2773S0O0.box := by decide +kernel
theorem sourceP0L4555S0O0 : source (0,4555,0,0) = some P0L4555S0O0.box := by decide +kernel
theorem sourceP0L4555S4O0 : source (0,4555,4,0) = some P0L4555S4O0.box := by decide +kernel
theorem sourceP0L4620S0O0 : source (0,4620,0,0) = some P0L4620S0O0.box := by decide +kernel
theorem sourceP0L4620S1O0 : source (0,4620,1,0) = some P0L4620S1O0.box := by decide +kernel
theorem sourceP0L4620S2O0 : source (0,4620,2,0) = some P0L4620S2O0.box := by decide +kernel
theorem sourceP0L4620S3O0 : source (0,4620,3,0) = some P0L4620S3O0.box := by decide +kernel
theorem sourceP0L4620S4O0 : source (0,4620,4,0) = some P0L4620S4O0.box := by decide +kernel
theorem sourceP0L4620S5O0 : source (0,4620,5,0) = some P0L4620S5O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (0,2737,0,0) ∨ k = (0,2737,1,0) ∨ k = (0,2737,2,0) ∨ k = (0,2770,0,0) ∨ k = (0,2770,1,0) ∨ k = (0,2770,2,0) ∨ k = (0,2770,3,0) ∨ k = (0,2773,0,0) ∨ k = (0,4555,0,0) ∨ k = (0,4555,4,0) ∨ k = (0,4620,0,0) ∨ k = (0,4620,1,0) ∨ k = (0,4620,2,0) ∨ k = (0,4620,3,0) ∨ k = (0,4620,4,0) ∨ k = (0,4620,5,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0000.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P0L2737S0O0.box = b := Option.some.inj (sourceP0L2737S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0003.rowP0L2737S0O0 p w inside
  · subst k
    have same : P0L2737S1O0.box = b := Option.some.inj (sourceP0L2737S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0003.rowP0L2737S1O0 p w inside
  · subst k
    have same : P0L2737S2O0.box = b := Option.some.inj (sourceP0L2737S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0003.rowP0L2737S2O0 p w inside
  · subst k
    have same : P0L2770S0O0.box = b := Option.some.inj (sourceP0L2770S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0003.rowP0L2770S0O0 p w inside
  · subst k
    have same : P0L2770S1O0.box = b := Option.some.inj (sourceP0L2770S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0003.rowP0L2770S1O0 p w inside
  · subst k
    have same : P0L2770S2O0.box = b := Option.some.inj (sourceP0L2770S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0003.rowP0L2770S2O0 p w inside
  · subst k
    have same : P0L2770S3O0.box = b := Option.some.inj (sourceP0L2770S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0003.rowP0L2770S3O0 p w inside
  · subst k
    have same : P0L2773S0O0.box = b := Option.some.inj (sourceP0L2773S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0003.rowP0L2773S0O0 p w inside
  · subst k
    have same : P0L4555S0O0.box = b := Option.some.inj (sourceP0L4555S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0003.rowP0L4555S0O0 p w inside
  · subst k
    have same : P0L4555S4O0.box = b := Option.some.inj (sourceP0L4555S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0003.rowP0L4555S4O0 p w inside
  · subst k
    have same : P0L4620S0O0.box = b := Option.some.inj (sourceP0L4620S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0003.rowP0L4620S0O0 p w inside
  · subst k
    have same : P0L4620S1O0.box = b := Option.some.inj (sourceP0L4620S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0003.rowP0L4620S1O0 p w inside
  · subst k
    have same : P0L4620S2O0.box = b := Option.some.inj (sourceP0L4620S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0003.rowP0L4620S2O0 p w inside
  · subst k
    have same : P0L4620S3O0.box = b := Option.some.inj (sourceP0L4620S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0003.rowP0L4620S3O0 p w inside
  · subst k
    have same : P0L4620S4O0.box = b := Option.some.inj (sourceP0L4620S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0003.rowP0L4620S4O0 p w inside
  · subst k
    have same : P0L4620S5O0.box = b := Option.some.inj (sourceP0L4620S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0003.rowP0L4620S5O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0000Block0003
