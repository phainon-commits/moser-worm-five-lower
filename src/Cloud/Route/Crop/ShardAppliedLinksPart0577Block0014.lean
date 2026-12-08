import Cloud.Route.Crop.AppliedLinksPart0577Block0014
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0577Block0014
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((577,858,4,0),P577L858S4O0.box),((577,858,5,0),P577L858S5O0.box),((577,858,6,0),P577L858S6O0.box),((577,858,7,0),P577L858S7O0.box),((577,858,8,0),P577L858S8O0.box),((577,859,0,0),P577L859S0O0.box),((577,859,1,0),P577L859S1O0.box),((577,859,2,0),P577L859S2O0.box),((577,861,0,0),P577L861S0O0.box),((577,861,1,0),P577L861S1O0.box),((577,861,2,0),P577L861S2O0.box),((577,861,3,0),P577L861S3O0.box),((577,861,4,0),P577L861S4O0.box),((577,861,5,0),P577L861S5O0.box),((577,861,6,0),P577L861S6O0.box),((577,861,7,0),P577L861S7O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP577L858S4O0 : source (577,858,4,0) = some P577L858S4O0.box := by decide +kernel
theorem sourceP577L858S5O0 : source (577,858,5,0) = some P577L858S5O0.box := by decide +kernel
theorem sourceP577L858S6O0 : source (577,858,6,0) = some P577L858S6O0.box := by decide +kernel
theorem sourceP577L858S7O0 : source (577,858,7,0) = some P577L858S7O0.box := by decide +kernel
theorem sourceP577L858S8O0 : source (577,858,8,0) = some P577L858S8O0.box := by decide +kernel
theorem sourceP577L859S0O0 : source (577,859,0,0) = some P577L859S0O0.box := by decide +kernel
theorem sourceP577L859S1O0 : source (577,859,1,0) = some P577L859S1O0.box := by decide +kernel
theorem sourceP577L859S2O0 : source (577,859,2,0) = some P577L859S2O0.box := by decide +kernel
theorem sourceP577L861S0O0 : source (577,861,0,0) = some P577L861S0O0.box := by decide +kernel
theorem sourceP577L861S1O0 : source (577,861,1,0) = some P577L861S1O0.box := by decide +kernel
theorem sourceP577L861S2O0 : source (577,861,2,0) = some P577L861S2O0.box := by decide +kernel
theorem sourceP577L861S3O0 : source (577,861,3,0) = some P577L861S3O0.box := by decide +kernel
theorem sourceP577L861S4O0 : source (577,861,4,0) = some P577L861S4O0.box := by decide +kernel
theorem sourceP577L861S5O0 : source (577,861,5,0) = some P577L861S5O0.box := by decide +kernel
theorem sourceP577L861S6O0 : source (577,861,6,0) = some P577L861S6O0.box := by decide +kernel
theorem sourceP577L861S7O0 : source (577,861,7,0) = some P577L861S7O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (577,858,4,0) ∨ k = (577,858,5,0) ∨ k = (577,858,6,0) ∨ k = (577,858,7,0) ∨ k = (577,858,8,0) ∨ k = (577,859,0,0) ∨ k = (577,859,1,0) ∨ k = (577,859,2,0) ∨ k = (577,861,0,0) ∨ k = (577,861,1,0) ∨ k = (577,861,2,0) ∨ k = (577,861,3,0) ∨ k = (577,861,4,0) ∨ k = (577,861,5,0) ∨ k = (577,861,6,0) ∨ k = (577,861,7,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0577.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P577L858S4O0.box = b := Option.some.inj (sourceP577L858S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0014.rowP577L858S4O0 p w inside
  · subst k
    have same : P577L858S5O0.box = b := Option.some.inj (sourceP577L858S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0014.rowP577L858S5O0 p w inside
  · subst k
    have same : P577L858S6O0.box = b := Option.some.inj (sourceP577L858S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0014.rowP577L858S6O0 p w inside
  · subst k
    have same : P577L858S7O0.box = b := Option.some.inj (sourceP577L858S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0014.rowP577L858S7O0 p w inside
  · subst k
    have same : P577L858S8O0.box = b := Option.some.inj (sourceP577L858S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0014.rowP577L858S8O0 p w inside
  · subst k
    have same : P577L859S0O0.box = b := Option.some.inj (sourceP577L859S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0014.rowP577L859S0O0 p w inside
  · subst k
    have same : P577L859S1O0.box = b := Option.some.inj (sourceP577L859S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0014.rowP577L859S1O0 p w inside
  · subst k
    have same : P577L859S2O0.box = b := Option.some.inj (sourceP577L859S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0014.rowP577L859S2O0 p w inside
  · subst k
    have same : P577L861S0O0.box = b := Option.some.inj (sourceP577L861S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0014.rowP577L861S0O0 p w inside
  · subst k
    have same : P577L861S1O0.box = b := Option.some.inj (sourceP577L861S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0014.rowP577L861S1O0 p w inside
  · subst k
    have same : P577L861S2O0.box = b := Option.some.inj (sourceP577L861S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0014.rowP577L861S2O0 p w inside
  · subst k
    have same : P577L861S3O0.box = b := Option.some.inj (sourceP577L861S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0014.rowP577L861S3O0 p w inside
  · subst k
    have same : P577L861S4O0.box = b := Option.some.inj (sourceP577L861S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0014.rowP577L861S4O0 p w inside
  · subst k
    have same : P577L861S5O0.box = b := Option.some.inj (sourceP577L861S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0014.rowP577L861S5O0 p w inside
  · subst k
    have same : P577L861S6O0.box = b := Option.some.inj (sourceP577L861S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0014.rowP577L861S6O0 p w inside
  · subst k
    have same : P577L861S7O0.box = b := Option.some.inj (sourceP577L861S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0014.rowP577L861S7O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0577Block0014
