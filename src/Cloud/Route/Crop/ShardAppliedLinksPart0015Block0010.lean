import Cloud.Route.Crop.AppliedLinksPart0015Block0010
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0015Block0010
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((15,4231,23,0),P15L4231S23O0.box),((15,4231,24,0),P15L4231S24O0.box),((15,4231,26,0),P15L4231S26O0.box),((15,4231,27,0),P15L4231S27O0.box),((15,4231,28,0),P15L4231S28O0.box),((15,4231,29,0),P15L4231S29O0.box),((15,4252,0,0),P15L4252S0O0.box),((15,4252,1,0),P15L4252S1O0.box),((15,4252,3,0),P15L4252S3O0.box),((15,4252,4,0),P15L4252S4O0.box),((15,4252,5,0),P15L4252S5O0.box),((15,4252,6,0),P15L4252S6O0.box),((15,4252,7,0),P15L4252S7O0.box),((15,4268,2,0),P15L4268S2O0.box),((15,4347,1,0),P15L4347S1O0.box),((15,4364,1,0),P15L4364S1O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP15L4231S23O0 : source (15,4231,23,0) = some P15L4231S23O0.box := by decide +kernel
theorem sourceP15L4231S24O0 : source (15,4231,24,0) = some P15L4231S24O0.box := by decide +kernel
theorem sourceP15L4231S26O0 : source (15,4231,26,0) = some P15L4231S26O0.box := by decide +kernel
theorem sourceP15L4231S27O0 : source (15,4231,27,0) = some P15L4231S27O0.box := by decide +kernel
theorem sourceP15L4231S28O0 : source (15,4231,28,0) = some P15L4231S28O0.box := by decide +kernel
theorem sourceP15L4231S29O0 : source (15,4231,29,0) = some P15L4231S29O0.box := by decide +kernel
theorem sourceP15L4252S0O0 : source (15,4252,0,0) = some P15L4252S0O0.box := by decide +kernel
theorem sourceP15L4252S1O0 : source (15,4252,1,0) = some P15L4252S1O0.box := by decide +kernel
theorem sourceP15L4252S3O0 : source (15,4252,3,0) = some P15L4252S3O0.box := by decide +kernel
theorem sourceP15L4252S4O0 : source (15,4252,4,0) = some P15L4252S4O0.box := by decide +kernel
theorem sourceP15L4252S5O0 : source (15,4252,5,0) = some P15L4252S5O0.box := by decide +kernel
theorem sourceP15L4252S6O0 : source (15,4252,6,0) = some P15L4252S6O0.box := by decide +kernel
theorem sourceP15L4252S7O0 : source (15,4252,7,0) = some P15L4252S7O0.box := by decide +kernel
theorem sourceP15L4268S2O0 : source (15,4268,2,0) = some P15L4268S2O0.box := by decide +kernel
theorem sourceP15L4347S1O0 : source (15,4347,1,0) = some P15L4347S1O0.box := by decide +kernel
theorem sourceP15L4364S1O0 : source (15,4364,1,0) = some P15L4364S1O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (15,4231,23,0) ∨ k = (15,4231,24,0) ∨ k = (15,4231,26,0) ∨ k = (15,4231,27,0) ∨ k = (15,4231,28,0) ∨ k = (15,4231,29,0) ∨ k = (15,4252,0,0) ∨ k = (15,4252,1,0) ∨ k = (15,4252,3,0) ∨ k = (15,4252,4,0) ∨ k = (15,4252,5,0) ∨ k = (15,4252,6,0) ∨ k = (15,4252,7,0) ∨ k = (15,4268,2,0) ∨ k = (15,4347,1,0) ∨ k = (15,4364,1,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0015.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P15L4231S23O0.box = b := Option.some.inj (sourceP15L4231S23O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0010.rowP15L4231S23O0 p w inside
  · subst k
    have same : P15L4231S24O0.box = b := Option.some.inj (sourceP15L4231S24O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0010.rowP15L4231S24O0 p w inside
  · subst k
    have same : P15L4231S26O0.box = b := Option.some.inj (sourceP15L4231S26O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0010.rowP15L4231S26O0 p w inside
  · subst k
    have same : P15L4231S27O0.box = b := Option.some.inj (sourceP15L4231S27O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0010.rowP15L4231S27O0 p w inside
  · subst k
    have same : P15L4231S28O0.box = b := Option.some.inj (sourceP15L4231S28O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0010.rowP15L4231S28O0 p w inside
  · subst k
    have same : P15L4231S29O0.box = b := Option.some.inj (sourceP15L4231S29O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0010.rowP15L4231S29O0 p w inside
  · subst k
    have same : P15L4252S0O0.box = b := Option.some.inj (sourceP15L4252S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0010.rowP15L4252S0O0 p w inside
  · subst k
    have same : P15L4252S1O0.box = b := Option.some.inj (sourceP15L4252S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0010.rowP15L4252S1O0 p w inside
  · subst k
    have same : P15L4252S3O0.box = b := Option.some.inj (sourceP15L4252S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0010.rowP15L4252S3O0 p w inside
  · subst k
    have same : P15L4252S4O0.box = b := Option.some.inj (sourceP15L4252S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0010.rowP15L4252S4O0 p w inside
  · subst k
    have same : P15L4252S5O0.box = b := Option.some.inj (sourceP15L4252S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0010.rowP15L4252S5O0 p w inside
  · subst k
    have same : P15L4252S6O0.box = b := Option.some.inj (sourceP15L4252S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0010.rowP15L4252S6O0 p w inside
  · subst k
    have same : P15L4252S7O0.box = b := Option.some.inj (sourceP15L4252S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0010.rowP15L4252S7O0 p w inside
  · subst k
    have same : P15L4268S2O0.box = b := Option.some.inj (sourceP15L4268S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0010.rowP15L4268S2O0 p w inside
  · subst k
    have same : P15L4347S1O0.box = b := Option.some.inj (sourceP15L4347S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0010.rowP15L4347S1O0 p w inside
  · subst k
    have same : P15L4364S1O0.box = b := Option.some.inj (sourceP15L4364S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0010.rowP15L4364S1O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0015Block0010
