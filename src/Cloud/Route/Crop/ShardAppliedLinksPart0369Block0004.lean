import Cloud.Route.Crop.AppliedLinksPart0369Block0004
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0369Block0004
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((369,689,0,0),P369L689S0O0.box),((369,704,6,0),P369L704S6O0.box),((369,714,0,0),P369L714S0O0.box),((369,714,1,0),P369L714S1O0.box),((369,719,6,0),P369L719S6O0.box),((369,722,4,0),P369L722S4O0.box),((369,724,3,0),P369L724S3O0.box),((369,725,0,0),P369L725S0O0.box),((369,725,1,0),P369L725S1O0.box),((369,725,4,0),P369L725S4O0.box),((369,767,4,0),P369L767S4O0.box),((369,769,0,0),P369L769S0O0.box),((369,769,1,0),P369L769S1O0.box),((369,785,6,0),P369L785S6O0.box),((369,790,0,0),P369L790S0O0.box),((369,790,7,0),P369L790S7O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP369L689S0O0 : source (369,689,0,0) = some P369L689S0O0.box := by decide +kernel
theorem sourceP369L704S6O0 : source (369,704,6,0) = some P369L704S6O0.box := by decide +kernel
theorem sourceP369L714S0O0 : source (369,714,0,0) = some P369L714S0O0.box := by decide +kernel
theorem sourceP369L714S1O0 : source (369,714,1,0) = some P369L714S1O0.box := by decide +kernel
theorem sourceP369L719S6O0 : source (369,719,6,0) = some P369L719S6O0.box := by decide +kernel
theorem sourceP369L722S4O0 : source (369,722,4,0) = some P369L722S4O0.box := by decide +kernel
theorem sourceP369L724S3O0 : source (369,724,3,0) = some P369L724S3O0.box := by decide +kernel
theorem sourceP369L725S0O0 : source (369,725,0,0) = some P369L725S0O0.box := by decide +kernel
theorem sourceP369L725S1O0 : source (369,725,1,0) = some P369L725S1O0.box := by decide +kernel
theorem sourceP369L725S4O0 : source (369,725,4,0) = some P369L725S4O0.box := by decide +kernel
theorem sourceP369L767S4O0 : source (369,767,4,0) = some P369L767S4O0.box := by decide +kernel
theorem sourceP369L769S0O0 : source (369,769,0,0) = some P369L769S0O0.box := by decide +kernel
theorem sourceP369L769S1O0 : source (369,769,1,0) = some P369L769S1O0.box := by decide +kernel
theorem sourceP369L785S6O0 : source (369,785,6,0) = some P369L785S6O0.box := by decide +kernel
theorem sourceP369L790S0O0 : source (369,790,0,0) = some P369L790S0O0.box := by decide +kernel
theorem sourceP369L790S7O0 : source (369,790,7,0) = some P369L790S7O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (369,689,0,0) ∨ k = (369,704,6,0) ∨ k = (369,714,0,0) ∨ k = (369,714,1,0) ∨ k = (369,719,6,0) ∨ k = (369,722,4,0) ∨ k = (369,724,3,0) ∨ k = (369,725,0,0) ∨ k = (369,725,1,0) ∨ k = (369,725,4,0) ∨ k = (369,767,4,0) ∨ k = (369,769,0,0) ∨ k = (369,769,1,0) ∨ k = (369,785,6,0) ∨ k = (369,790,0,0) ∨ k = (369,790,7,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0369.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P369L689S0O0.box = b := Option.some.inj (sourceP369L689S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0004.rowP369L689S0O0 p w inside
  · subst k
    have same : P369L704S6O0.box = b := Option.some.inj (sourceP369L704S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0004.rowP369L704S6O0 p w inside
  · subst k
    have same : P369L714S0O0.box = b := Option.some.inj (sourceP369L714S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0004.rowP369L714S0O0 p w inside
  · subst k
    have same : P369L714S1O0.box = b := Option.some.inj (sourceP369L714S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0004.rowP369L714S1O0 p w inside
  · subst k
    have same : P369L719S6O0.box = b := Option.some.inj (sourceP369L719S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0004.rowP369L719S6O0 p w inside
  · subst k
    have same : P369L722S4O0.box = b := Option.some.inj (sourceP369L722S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0004.rowP369L722S4O0 p w inside
  · subst k
    have same : P369L724S3O0.box = b := Option.some.inj (sourceP369L724S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0004.rowP369L724S3O0 p w inside
  · subst k
    have same : P369L725S0O0.box = b := Option.some.inj (sourceP369L725S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0004.rowP369L725S0O0 p w inside
  · subst k
    have same : P369L725S1O0.box = b := Option.some.inj (sourceP369L725S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0004.rowP369L725S1O0 p w inside
  · subst k
    have same : P369L725S4O0.box = b := Option.some.inj (sourceP369L725S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0004.rowP369L725S4O0 p w inside
  · subst k
    have same : P369L767S4O0.box = b := Option.some.inj (sourceP369L767S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0004.rowP369L767S4O0 p w inside
  · subst k
    have same : P369L769S0O0.box = b := Option.some.inj (sourceP369L769S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0004.rowP369L769S0O0 p w inside
  · subst k
    have same : P369L769S1O0.box = b := Option.some.inj (sourceP369L769S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0004.rowP369L769S1O0 p w inside
  · subst k
    have same : P369L785S6O0.box = b := Option.some.inj (sourceP369L785S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0004.rowP369L785S6O0 p w inside
  · subst k
    have same : P369L790S0O0.box = b := Option.some.inj (sourceP369L790S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0004.rowP369L790S0O0 p w inside
  · subst k
    have same : P369L790S7O0.box = b := Option.some.inj (sourceP369L790S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0004.rowP369L790S7O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0369Block0004
