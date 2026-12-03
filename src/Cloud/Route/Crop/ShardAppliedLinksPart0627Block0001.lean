import Cloud.Route.Crop.AppliedLinksPart0627Block0001
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0627Block0001
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((627,865,0,0),P627L865S0O0.box),((627,1083,0,0),P627L1083S0O0.box),((627,1083,1,0),P627L1083S1O0.box),((627,1083,2,0),P627L1083S2O0.box),((627,1083,3,0),P627L1083S3O0.box),((627,1083,4,0),P627L1083S4O0.box),((627,1083,5,0),P627L1083S5O0.box),((627,1083,7,0),P627L1083S7O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP627L865S0O0 : source (627,865,0,0) = some P627L865S0O0.box := by decide +kernel
theorem sourceP627L1083S0O0 : source (627,1083,0,0) = some P627L1083S0O0.box := by decide +kernel
theorem sourceP627L1083S1O0 : source (627,1083,1,0) = some P627L1083S1O0.box := by decide +kernel
theorem sourceP627L1083S2O0 : source (627,1083,2,0) = some P627L1083S2O0.box := by decide +kernel
theorem sourceP627L1083S3O0 : source (627,1083,3,0) = some P627L1083S3O0.box := by decide +kernel
theorem sourceP627L1083S4O0 : source (627,1083,4,0) = some P627L1083S4O0.box := by decide +kernel
theorem sourceP627L1083S5O0 : source (627,1083,5,0) = some P627L1083S5O0.box := by decide +kernel
theorem sourceP627L1083S7O0 : source (627,1083,7,0) = some P627L1083S7O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (627,865,0,0) ∨ k = (627,1083,0,0) ∨ k = (627,1083,1,0) ∨ k = (627,1083,2,0) ∨ k = (627,1083,3,0) ∨ k = (627,1083,4,0) ∨ k = (627,1083,5,0) ∨ k = (627,1083,7,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0627.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7
  · subst k
    have same : P627L865S0O0.box = b := Option.some.inj (sourceP627L865S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0627Block0001.rowP627L865S0O0 p w inside
  · subst k
    have same : P627L1083S0O0.box = b := Option.some.inj (sourceP627L1083S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0627Block0001.rowP627L1083S0O0 p w inside
  · subst k
    have same : P627L1083S1O0.box = b := Option.some.inj (sourceP627L1083S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0627Block0001.rowP627L1083S1O0 p w inside
  · subst k
    have same : P627L1083S2O0.box = b := Option.some.inj (sourceP627L1083S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0627Block0001.rowP627L1083S2O0 p w inside
  · subst k
    have same : P627L1083S3O0.box = b := Option.some.inj (sourceP627L1083S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0627Block0001.rowP627L1083S3O0 p w inside
  · subst k
    have same : P627L1083S4O0.box = b := Option.some.inj (sourceP627L1083S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0627Block0001.rowP627L1083S4O0 p w inside
  · subst k
    have same : P627L1083S5O0.box = b := Option.some.inj (sourceP627L1083S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0627Block0001.rowP627L1083S5O0 p w inside
  · subst k
    have same : P627L1083S7O0.box = b := Option.some.inj (sourceP627L1083S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0627Block0001.rowP627L1083S7O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0627Block0001
