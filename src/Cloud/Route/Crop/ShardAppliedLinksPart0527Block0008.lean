import Cloud.Route.Crop.AppliedLinksPart0527Block0008
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0527Block0008
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((527,620,9,0),P527L620S9O0.box),((527,620,13,0),P527L620S13O0.box),((527,620,20,0),P527L620S20O0.box),((527,624,0,0),P527L624S0O0.box),((527,624,1,0),P527L624S1O0.box),((527,624,2,0),P527L624S2O0.box),((527,628,0,0),P527L628S0O0.box),((527,628,1,0),P527L628S1O0.box),((527,628,2,0),P527L628S2O0.box),((527,628,3,0),P527L628S3O0.box),((527,628,7,0),P527L628S7O0.box),((527,628,9,0),P527L628S9O0.box),((527,628,10,0),P527L628S10O0.box),((527,640,0,0),P527L640S0O0.box),((527,640,1,0),P527L640S1O0.box),((527,640,2,0),P527L640S2O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP527L620S9O0 : source (527,620,9,0) = some P527L620S9O0.box := by decide +kernel
theorem sourceP527L620S13O0 : source (527,620,13,0) = some P527L620S13O0.box := by decide +kernel
theorem sourceP527L620S20O0 : source (527,620,20,0) = some P527L620S20O0.box := by decide +kernel
theorem sourceP527L624S0O0 : source (527,624,0,0) = some P527L624S0O0.box := by decide +kernel
theorem sourceP527L624S1O0 : source (527,624,1,0) = some P527L624S1O0.box := by decide +kernel
theorem sourceP527L624S2O0 : source (527,624,2,0) = some P527L624S2O0.box := by decide +kernel
theorem sourceP527L628S0O0 : source (527,628,0,0) = some P527L628S0O0.box := by decide +kernel
theorem sourceP527L628S1O0 : source (527,628,1,0) = some P527L628S1O0.box := by decide +kernel
theorem sourceP527L628S2O0 : source (527,628,2,0) = some P527L628S2O0.box := by decide +kernel
theorem sourceP527L628S3O0 : source (527,628,3,0) = some P527L628S3O0.box := by decide +kernel
theorem sourceP527L628S7O0 : source (527,628,7,0) = some P527L628S7O0.box := by decide +kernel
theorem sourceP527L628S9O0 : source (527,628,9,0) = some P527L628S9O0.box := by decide +kernel
theorem sourceP527L628S10O0 : source (527,628,10,0) = some P527L628S10O0.box := by decide +kernel
theorem sourceP527L640S0O0 : source (527,640,0,0) = some P527L640S0O0.box := by decide +kernel
theorem sourceP527L640S1O0 : source (527,640,1,0) = some P527L640S1O0.box := by decide +kernel
theorem sourceP527L640S2O0 : source (527,640,2,0) = some P527L640S2O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (527,620,9,0) ∨ k = (527,620,13,0) ∨ k = (527,620,20,0) ∨ k = (527,624,0,0) ∨ k = (527,624,1,0) ∨ k = (527,624,2,0) ∨ k = (527,628,0,0) ∨ k = (527,628,1,0) ∨ k = (527,628,2,0) ∨ k = (527,628,3,0) ∨ k = (527,628,7,0) ∨ k = (527,628,9,0) ∨ k = (527,628,10,0) ∨ k = (527,640,0,0) ∨ k = (527,640,1,0) ∨ k = (527,640,2,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0527.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P527L620S9O0.box = b := Option.some.inj (sourceP527L620S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0008.rowP527L620S9O0 p w inside
  · subst k
    have same : P527L620S13O0.box = b := Option.some.inj (sourceP527L620S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0008.rowP527L620S13O0 p w inside
  · subst k
    have same : P527L620S20O0.box = b := Option.some.inj (sourceP527L620S20O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0008.rowP527L620S20O0 p w inside
  · subst k
    have same : P527L624S0O0.box = b := Option.some.inj (sourceP527L624S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0008.rowP527L624S0O0 p w inside
  · subst k
    have same : P527L624S1O0.box = b := Option.some.inj (sourceP527L624S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0008.rowP527L624S1O0 p w inside
  · subst k
    have same : P527L624S2O0.box = b := Option.some.inj (sourceP527L624S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0008.rowP527L624S2O0 p w inside
  · subst k
    have same : P527L628S0O0.box = b := Option.some.inj (sourceP527L628S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0008.rowP527L628S0O0 p w inside
  · subst k
    have same : P527L628S1O0.box = b := Option.some.inj (sourceP527L628S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0008.rowP527L628S1O0 p w inside
  · subst k
    have same : P527L628S2O0.box = b := Option.some.inj (sourceP527L628S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0008.rowP527L628S2O0 p w inside
  · subst k
    have same : P527L628S3O0.box = b := Option.some.inj (sourceP527L628S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0008.rowP527L628S3O0 p w inside
  · subst k
    have same : P527L628S7O0.box = b := Option.some.inj (sourceP527L628S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0008.rowP527L628S7O0 p w inside
  · subst k
    have same : P527L628S9O0.box = b := Option.some.inj (sourceP527L628S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0008.rowP527L628S9O0 p w inside
  · subst k
    have same : P527L628S10O0.box = b := Option.some.inj (sourceP527L628S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0008.rowP527L628S10O0 p w inside
  · subst k
    have same : P527L640S0O0.box = b := Option.some.inj (sourceP527L640S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0008.rowP527L640S0O0 p w inside
  · subst k
    have same : P527L640S1O0.box = b := Option.some.inj (sourceP527L640S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0008.rowP527L640S1O0 p w inside
  · subst k
    have same : P527L640S2O0.box = b := Option.some.inj (sourceP527L640S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0008.rowP527L640S2O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0527Block0008
