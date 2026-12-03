import Cloud.Route.Crop.AppliedLinksPart0593Block0006
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0593Block0006
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((593,2012,1,0),P593L2012S1O0.box),((593,2012,2,0),P593L2012S2O0.box),((593,2012,3,0),P593L2012S3O0.box),((593,2012,4,0),P593L2012S4O0.box),((593,2012,5,0),P593L2012S5O0.box),((593,2013,0,0),P593L2013S0O0.box),((593,2013,1,0),P593L2013S1O0.box),((593,2013,2,0),P593L2013S2O0.box),((593,2013,3,0),P593L2013S3O0.box),((593,2013,4,0),P593L2013S4O0.box),((593,2013,5,0),P593L2013S5O0.box),((593,2013,6,0),P593L2013S6O0.box),((593,2013,7,0),P593L2013S7O0.box),((593,2038,0,0),P593L2038S0O0.box),((593,2080,0,0),P593L2080S0O0.box),((593,2114,1,0),P593L2114S1O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP593L2012S1O0 : source (593,2012,1,0) = some P593L2012S1O0.box := by decide +kernel
theorem sourceP593L2012S2O0 : source (593,2012,2,0) = some P593L2012S2O0.box := by decide +kernel
theorem sourceP593L2012S3O0 : source (593,2012,3,0) = some P593L2012S3O0.box := by decide +kernel
theorem sourceP593L2012S4O0 : source (593,2012,4,0) = some P593L2012S4O0.box := by decide +kernel
theorem sourceP593L2012S5O0 : source (593,2012,5,0) = some P593L2012S5O0.box := by decide +kernel
theorem sourceP593L2013S0O0 : source (593,2013,0,0) = some P593L2013S0O0.box := by decide +kernel
theorem sourceP593L2013S1O0 : source (593,2013,1,0) = some P593L2013S1O0.box := by decide +kernel
theorem sourceP593L2013S2O0 : source (593,2013,2,0) = some P593L2013S2O0.box := by decide +kernel
theorem sourceP593L2013S3O0 : source (593,2013,3,0) = some P593L2013S3O0.box := by decide +kernel
theorem sourceP593L2013S4O0 : source (593,2013,4,0) = some P593L2013S4O0.box := by decide +kernel
theorem sourceP593L2013S5O0 : source (593,2013,5,0) = some P593L2013S5O0.box := by decide +kernel
theorem sourceP593L2013S6O0 : source (593,2013,6,0) = some P593L2013S6O0.box := by decide +kernel
theorem sourceP593L2013S7O0 : source (593,2013,7,0) = some P593L2013S7O0.box := by decide +kernel
theorem sourceP593L2038S0O0 : source (593,2038,0,0) = some P593L2038S0O0.box := by decide +kernel
theorem sourceP593L2080S0O0 : source (593,2080,0,0) = some P593L2080S0O0.box := by decide +kernel
theorem sourceP593L2114S1O0 : source (593,2114,1,0) = some P593L2114S1O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (593,2012,1,0) ∨ k = (593,2012,2,0) ∨ k = (593,2012,3,0) ∨ k = (593,2012,4,0) ∨ k = (593,2012,5,0) ∨ k = (593,2013,0,0) ∨ k = (593,2013,1,0) ∨ k = (593,2013,2,0) ∨ k = (593,2013,3,0) ∨ k = (593,2013,4,0) ∨ k = (593,2013,5,0) ∨ k = (593,2013,6,0) ∨ k = (593,2013,7,0) ∨ k = (593,2038,0,0) ∨ k = (593,2080,0,0) ∨ k = (593,2114,1,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0593.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P593L2012S1O0.box = b := Option.some.inj (sourceP593L2012S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0593Block0006.rowP593L2012S1O0 p w inside
  · subst k
    have same : P593L2012S2O0.box = b := Option.some.inj (sourceP593L2012S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0593Block0006.rowP593L2012S2O0 p w inside
  · subst k
    have same : P593L2012S3O0.box = b := Option.some.inj (sourceP593L2012S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0593Block0006.rowP593L2012S3O0 p w inside
  · subst k
    have same : P593L2012S4O0.box = b := Option.some.inj (sourceP593L2012S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0593Block0006.rowP593L2012S4O0 p w inside
  · subst k
    have same : P593L2012S5O0.box = b := Option.some.inj (sourceP593L2012S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0593Block0006.rowP593L2012S5O0 p w inside
  · subst k
    have same : P593L2013S0O0.box = b := Option.some.inj (sourceP593L2013S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0593Block0006.rowP593L2013S0O0 p w inside
  · subst k
    have same : P593L2013S1O0.box = b := Option.some.inj (sourceP593L2013S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0593Block0006.rowP593L2013S1O0 p w inside
  · subst k
    have same : P593L2013S2O0.box = b := Option.some.inj (sourceP593L2013S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0593Block0006.rowP593L2013S2O0 p w inside
  · subst k
    have same : P593L2013S3O0.box = b := Option.some.inj (sourceP593L2013S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0593Block0006.rowP593L2013S3O0 p w inside
  · subst k
    have same : P593L2013S4O0.box = b := Option.some.inj (sourceP593L2013S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0593Block0006.rowP593L2013S4O0 p w inside
  · subst k
    have same : P593L2013S5O0.box = b := Option.some.inj (sourceP593L2013S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0593Block0006.rowP593L2013S5O0 p w inside
  · subst k
    have same : P593L2013S6O0.box = b := Option.some.inj (sourceP593L2013S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0593Block0006.rowP593L2013S6O0 p w inside
  · subst k
    have same : P593L2013S7O0.box = b := Option.some.inj (sourceP593L2013S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0593Block0006.rowP593L2013S7O0 p w inside
  · subst k
    have same : P593L2038S0O0.box = b := Option.some.inj (sourceP593L2038S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0593Block0006.rowP593L2038S0O0 p w inside
  · subst k
    have same : P593L2080S0O0.box = b := Option.some.inj (sourceP593L2080S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0593Block0006.rowP593L2080S0O0 p w inside
  · subst k
    have same : P593L2114S1O0.box = b := Option.some.inj (sourceP593L2114S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0593Block0006.rowP593L2114S1O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0593Block0006
