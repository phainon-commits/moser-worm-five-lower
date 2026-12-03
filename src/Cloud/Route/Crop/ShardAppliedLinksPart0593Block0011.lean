import Cloud.Route.Crop.AppliedLinksPart0593Block0011
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0593Block0011
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((593,2467,2,0),P593L2467S2O0.box),((593,2467,3,0),P593L2467S3O0.box),((593,2467,4,0),P593L2467S4O0.box),((593,2474,0,0),P593L2474S0O0.box),((593,2474,1,0),P593L2474S1O0.box),((593,2474,2,0),P593L2474S2O0.box),((593,2474,3,0),P593L2474S3O0.box),((593,2474,4,0),P593L2474S4O0.box),((593,2482,0,0),P593L2482S0O0.box),((593,2482,1,0),P593L2482S1O0.box),((593,2482,2,0),P593L2482S2O0.box),((593,2482,5,0),P593L2482S5O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP593L2467S2O0 : source (593,2467,2,0) = some P593L2467S2O0.box := by decide +kernel
theorem sourceP593L2467S3O0 : source (593,2467,3,0) = some P593L2467S3O0.box := by decide +kernel
theorem sourceP593L2467S4O0 : source (593,2467,4,0) = some P593L2467S4O0.box := by decide +kernel
theorem sourceP593L2474S0O0 : source (593,2474,0,0) = some P593L2474S0O0.box := by decide +kernel
theorem sourceP593L2474S1O0 : source (593,2474,1,0) = some P593L2474S1O0.box := by decide +kernel
theorem sourceP593L2474S2O0 : source (593,2474,2,0) = some P593L2474S2O0.box := by decide +kernel
theorem sourceP593L2474S3O0 : source (593,2474,3,0) = some P593L2474S3O0.box := by decide +kernel
theorem sourceP593L2474S4O0 : source (593,2474,4,0) = some P593L2474S4O0.box := by decide +kernel
theorem sourceP593L2482S0O0 : source (593,2482,0,0) = some P593L2482S0O0.box := by decide +kernel
theorem sourceP593L2482S1O0 : source (593,2482,1,0) = some P593L2482S1O0.box := by decide +kernel
theorem sourceP593L2482S2O0 : source (593,2482,2,0) = some P593L2482S2O0.box := by decide +kernel
theorem sourceP593L2482S5O0 : source (593,2482,5,0) = some P593L2482S5O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (593,2467,2,0) ∨ k = (593,2467,3,0) ∨ k = (593,2467,4,0) ∨ k = (593,2474,0,0) ∨ k = (593,2474,1,0) ∨ k = (593,2474,2,0) ∨ k = (593,2474,3,0) ∨ k = (593,2474,4,0) ∨ k = (593,2482,0,0) ∨ k = (593,2482,1,0) ∨ k = (593,2482,2,0) ∨ k = (593,2482,5,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0593.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11
  · subst k
    have same : P593L2467S2O0.box = b := Option.some.inj (sourceP593L2467S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0593Block0011.rowP593L2467S2O0 p w inside
  · subst k
    have same : P593L2467S3O0.box = b := Option.some.inj (sourceP593L2467S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0593Block0011.rowP593L2467S3O0 p w inside
  · subst k
    have same : P593L2467S4O0.box = b := Option.some.inj (sourceP593L2467S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0593Block0011.rowP593L2467S4O0 p w inside
  · subst k
    have same : P593L2474S0O0.box = b := Option.some.inj (sourceP593L2474S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0593Block0011.rowP593L2474S0O0 p w inside
  · subst k
    have same : P593L2474S1O0.box = b := Option.some.inj (sourceP593L2474S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0593Block0011.rowP593L2474S1O0 p w inside
  · subst k
    have same : P593L2474S2O0.box = b := Option.some.inj (sourceP593L2474S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0593Block0011.rowP593L2474S2O0 p w inside
  · subst k
    have same : P593L2474S3O0.box = b := Option.some.inj (sourceP593L2474S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0593Block0011.rowP593L2474S3O0 p w inside
  · subst k
    have same : P593L2474S4O0.box = b := Option.some.inj (sourceP593L2474S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0593Block0011.rowP593L2474S4O0 p w inside
  · subst k
    have same : P593L2482S0O0.box = b := Option.some.inj (sourceP593L2482S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0593Block0011.rowP593L2482S0O0 p w inside
  · subst k
    have same : P593L2482S1O0.box = b := Option.some.inj (sourceP593L2482S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0593Block0011.rowP593L2482S1O0 p w inside
  · subst k
    have same : P593L2482S2O0.box = b := Option.some.inj (sourceP593L2482S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0593Block0011.rowP593L2482S2O0 p w inside
  · subst k
    have same : P593L2482S5O0.box = b := Option.some.inj (sourceP593L2482S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0593Block0011.rowP593L2482S5O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0593Block0011
