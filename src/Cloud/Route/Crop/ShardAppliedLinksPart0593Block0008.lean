import Cloud.Route.Crop.AppliedLinksPart0593Block0008
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0593Block0008
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((593,2162,1,0),P593L2162S1O0.box),((593,2162,3,0),P593L2162S3O0.box),((593,2162,5,0),P593L2162S5O0.box),((593,2162,6,0),P593L2162S6O0.box),((593,2179,0,0),P593L2179S0O0.box),((593,2179,1,0),P593L2179S1O0.box),((593,2180,0,0),P593L2180S0O0.box),((593,2190,0,0),P593L2190S0O0.box),((593,2197,0,0),P593L2197S0O0.box),((593,2197,1,0),P593L2197S1O0.box),((593,2197,2,0),P593L2197S2O0.box),((593,2207,0,0),P593L2207S0O0.box),((593,2209,0,0),P593L2209S0O0.box),((593,2210,0,0),P593L2210S0O0.box),((593,2210,1,0),P593L2210S1O0.box),((593,2210,2,0),P593L2210S2O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP593L2162S1O0 : source (593,2162,1,0) = some P593L2162S1O0.box := by decide +kernel
theorem sourceP593L2162S3O0 : source (593,2162,3,0) = some P593L2162S3O0.box := by decide +kernel
theorem sourceP593L2162S5O0 : source (593,2162,5,0) = some P593L2162S5O0.box := by decide +kernel
theorem sourceP593L2162S6O0 : source (593,2162,6,0) = some P593L2162S6O0.box := by decide +kernel
theorem sourceP593L2179S0O0 : source (593,2179,0,0) = some P593L2179S0O0.box := by decide +kernel
theorem sourceP593L2179S1O0 : source (593,2179,1,0) = some P593L2179S1O0.box := by decide +kernel
theorem sourceP593L2180S0O0 : source (593,2180,0,0) = some P593L2180S0O0.box := by decide +kernel
theorem sourceP593L2190S0O0 : source (593,2190,0,0) = some P593L2190S0O0.box := by decide +kernel
theorem sourceP593L2197S0O0 : source (593,2197,0,0) = some P593L2197S0O0.box := by decide +kernel
theorem sourceP593L2197S1O0 : source (593,2197,1,0) = some P593L2197S1O0.box := by decide +kernel
theorem sourceP593L2197S2O0 : source (593,2197,2,0) = some P593L2197S2O0.box := by decide +kernel
theorem sourceP593L2207S0O0 : source (593,2207,0,0) = some P593L2207S0O0.box := by decide +kernel
theorem sourceP593L2209S0O0 : source (593,2209,0,0) = some P593L2209S0O0.box := by decide +kernel
theorem sourceP593L2210S0O0 : source (593,2210,0,0) = some P593L2210S0O0.box := by decide +kernel
theorem sourceP593L2210S1O0 : source (593,2210,1,0) = some P593L2210S1O0.box := by decide +kernel
theorem sourceP593L2210S2O0 : source (593,2210,2,0) = some P593L2210S2O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (593,2162,1,0) ∨ k = (593,2162,3,0) ∨ k = (593,2162,5,0) ∨ k = (593,2162,6,0) ∨ k = (593,2179,0,0) ∨ k = (593,2179,1,0) ∨ k = (593,2180,0,0) ∨ k = (593,2190,0,0) ∨ k = (593,2197,0,0) ∨ k = (593,2197,1,0) ∨ k = (593,2197,2,0) ∨ k = (593,2207,0,0) ∨ k = (593,2209,0,0) ∨ k = (593,2210,0,0) ∨ k = (593,2210,1,0) ∨ k = (593,2210,2,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0593.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P593L2162S1O0.box = b := Option.some.inj (sourceP593L2162S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0593Block0008.rowP593L2162S1O0 p w inside
  · subst k
    have same : P593L2162S3O0.box = b := Option.some.inj (sourceP593L2162S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0593Block0008.rowP593L2162S3O0 p w inside
  · subst k
    have same : P593L2162S5O0.box = b := Option.some.inj (sourceP593L2162S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0593Block0008.rowP593L2162S5O0 p w inside
  · subst k
    have same : P593L2162S6O0.box = b := Option.some.inj (sourceP593L2162S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0593Block0008.rowP593L2162S6O0 p w inside
  · subst k
    have same : P593L2179S0O0.box = b := Option.some.inj (sourceP593L2179S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0593Block0008.rowP593L2179S0O0 p w inside
  · subst k
    have same : P593L2179S1O0.box = b := Option.some.inj (sourceP593L2179S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0593Block0008.rowP593L2179S1O0 p w inside
  · subst k
    have same : P593L2180S0O0.box = b := Option.some.inj (sourceP593L2180S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0593Block0008.rowP593L2180S0O0 p w inside
  · subst k
    have same : P593L2190S0O0.box = b := Option.some.inj (sourceP593L2190S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0593Block0008.rowP593L2190S0O0 p w inside
  · subst k
    have same : P593L2197S0O0.box = b := Option.some.inj (sourceP593L2197S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0593Block0008.rowP593L2197S0O0 p w inside
  · subst k
    have same : P593L2197S1O0.box = b := Option.some.inj (sourceP593L2197S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0593Block0008.rowP593L2197S1O0 p w inside
  · subst k
    have same : P593L2197S2O0.box = b := Option.some.inj (sourceP593L2197S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0593Block0008.rowP593L2197S2O0 p w inside
  · subst k
    have same : P593L2207S0O0.box = b := Option.some.inj (sourceP593L2207S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0593Block0008.rowP593L2207S0O0 p w inside
  · subst k
    have same : P593L2209S0O0.box = b := Option.some.inj (sourceP593L2209S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0593Block0008.rowP593L2209S0O0 p w inside
  · subst k
    have same : P593L2210S0O0.box = b := Option.some.inj (sourceP593L2210S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0593Block0008.rowP593L2210S0O0 p w inside
  · subst k
    have same : P593L2210S1O0.box = b := Option.some.inj (sourceP593L2210S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0593Block0008.rowP593L2210S1O0 p w inside
  · subst k
    have same : P593L2210S2O0.box = b := Option.some.inj (sourceP593L2210S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0593Block0008.rowP593L2210S2O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0593Block0008
