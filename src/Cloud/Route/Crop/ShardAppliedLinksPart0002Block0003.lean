import Cloud.Route.Crop.AppliedLinksPart0002Block0003
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0002Block0003
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((2,671,1,0),P2L671S1O0.box),((2,671,3,0),P2L671S3O0.box),((2,671,6,0),P2L671S6O0.box),((2,858,0,0),P2L858S0O0.box),((2,858,1,0),P2L858S1O0.box),((2,858,2,0),P2L858S2O0.box),((2,858,3,0),P2L858S3O0.box),((2,930,0,0),P2L930S0O0.box),((2,930,1,0),P2L930S1O0.box),((2,930,2,0),P2L930S2O0.box),((2,930,4,0),P2L930S4O0.box),((2,930,6,0),P2L930S6O0.box),((2,930,7,0),P2L930S7O0.box),((2,935,0,0),P2L935S0O0.box),((2,935,1,0),P2L935S1O0.box),((2,935,2,0),P2L935S2O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP2L671S1O0 : source (2,671,1,0) = some P2L671S1O0.box := by decide +kernel
theorem sourceP2L671S3O0 : source (2,671,3,0) = some P2L671S3O0.box := by decide +kernel
theorem sourceP2L671S6O0 : source (2,671,6,0) = some P2L671S6O0.box := by decide +kernel
theorem sourceP2L858S0O0 : source (2,858,0,0) = some P2L858S0O0.box := by decide +kernel
theorem sourceP2L858S1O0 : source (2,858,1,0) = some P2L858S1O0.box := by decide +kernel
theorem sourceP2L858S2O0 : source (2,858,2,0) = some P2L858S2O0.box := by decide +kernel
theorem sourceP2L858S3O0 : source (2,858,3,0) = some P2L858S3O0.box := by decide +kernel
theorem sourceP2L930S0O0 : source (2,930,0,0) = some P2L930S0O0.box := by decide +kernel
theorem sourceP2L930S1O0 : source (2,930,1,0) = some P2L930S1O0.box := by decide +kernel
theorem sourceP2L930S2O0 : source (2,930,2,0) = some P2L930S2O0.box := by decide +kernel
theorem sourceP2L930S4O0 : source (2,930,4,0) = some P2L930S4O0.box := by decide +kernel
theorem sourceP2L930S6O0 : source (2,930,6,0) = some P2L930S6O0.box := by decide +kernel
theorem sourceP2L930S7O0 : source (2,930,7,0) = some P2L930S7O0.box := by decide +kernel
theorem sourceP2L935S0O0 : source (2,935,0,0) = some P2L935S0O0.box := by decide +kernel
theorem sourceP2L935S1O0 : source (2,935,1,0) = some P2L935S1O0.box := by decide +kernel
theorem sourceP2L935S2O0 : source (2,935,2,0) = some P2L935S2O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (2,671,1,0) ∨ k = (2,671,3,0) ∨ k = (2,671,6,0) ∨ k = (2,858,0,0) ∨ k = (2,858,1,0) ∨ k = (2,858,2,0) ∨ k = (2,858,3,0) ∨ k = (2,930,0,0) ∨ k = (2,930,1,0) ∨ k = (2,930,2,0) ∨ k = (2,930,4,0) ∨ k = (2,930,6,0) ∨ k = (2,930,7,0) ∨ k = (2,935,0,0) ∨ k = (2,935,1,0) ∨ k = (2,935,2,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0002.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P2L671S1O0.box = b := Option.some.inj (sourceP2L671S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0002Block0003.rowP2L671S1O0 p w inside
  · subst k
    have same : P2L671S3O0.box = b := Option.some.inj (sourceP2L671S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0002Block0003.rowP2L671S3O0 p w inside
  · subst k
    have same : P2L671S6O0.box = b := Option.some.inj (sourceP2L671S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0002Block0003.rowP2L671S6O0 p w inside
  · subst k
    have same : P2L858S0O0.box = b := Option.some.inj (sourceP2L858S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0002Block0003.rowP2L858S0O0 p w inside
  · subst k
    have same : P2L858S1O0.box = b := Option.some.inj (sourceP2L858S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0002Block0003.rowP2L858S1O0 p w inside
  · subst k
    have same : P2L858S2O0.box = b := Option.some.inj (sourceP2L858S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0002Block0003.rowP2L858S2O0 p w inside
  · subst k
    have same : P2L858S3O0.box = b := Option.some.inj (sourceP2L858S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0002Block0003.rowP2L858S3O0 p w inside
  · subst k
    have same : P2L930S0O0.box = b := Option.some.inj (sourceP2L930S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0002Block0003.rowP2L930S0O0 p w inside
  · subst k
    have same : P2L930S1O0.box = b := Option.some.inj (sourceP2L930S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0002Block0003.rowP2L930S1O0 p w inside
  · subst k
    have same : P2L930S2O0.box = b := Option.some.inj (sourceP2L930S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0002Block0003.rowP2L930S2O0 p w inside
  · subst k
    have same : P2L930S4O0.box = b := Option.some.inj (sourceP2L930S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0002Block0003.rowP2L930S4O0 p w inside
  · subst k
    have same : P2L930S6O0.box = b := Option.some.inj (sourceP2L930S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0002Block0003.rowP2L930S6O0 p w inside
  · subst k
    have same : P2L930S7O0.box = b := Option.some.inj (sourceP2L930S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0002Block0003.rowP2L930S7O0 p w inside
  · subst k
    have same : P2L935S0O0.box = b := Option.some.inj (sourceP2L935S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0002Block0003.rowP2L935S0O0 p w inside
  · subst k
    have same : P2L935S1O0.box = b := Option.some.inj (sourceP2L935S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0002Block0003.rowP2L935S1O0 p w inside
  · subst k
    have same : P2L935S2O0.box = b := Option.some.inj (sourceP2L935S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0002Block0003.rowP2L935S2O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0002Block0003
