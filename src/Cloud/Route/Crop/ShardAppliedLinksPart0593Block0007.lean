import Cloud.Route.Crop.AppliedLinksPart0593Block0007
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0593Block0007
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((593,2114,2,0),P593L2114S2O0.box),((593,2114,3,0),P593L2114S3O0.box),((593,2114,4,0),P593L2114S4O0.box),((593,2114,5,0),P593L2114S5O0.box),((593,2117,0,0),P593L2117S0O0.box),((593,2117,1,0),P593L2117S1O0.box),((593,2121,0,0),P593L2121S0O0.box),((593,2121,1,0),P593L2121S1O0.box),((593,2121,2,0),P593L2121S2O0.box),((593,2121,3,0),P593L2121S3O0.box),((593,2121,4,0),P593L2121S4O0.box),((593,2125,0,0),P593L2125S0O0.box),((593,2125,1,0),P593L2125S1O0.box),((593,2125,2,0),P593L2125S2O0.box),((593,2125,4,0),P593L2125S4O0.box),((593,2162,0,0),P593L2162S0O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP593L2114S2O0 : source (593,2114,2,0) = some P593L2114S2O0.box := by decide +kernel
theorem sourceP593L2114S3O0 : source (593,2114,3,0) = some P593L2114S3O0.box := by decide +kernel
theorem sourceP593L2114S4O0 : source (593,2114,4,0) = some P593L2114S4O0.box := by decide +kernel
theorem sourceP593L2114S5O0 : source (593,2114,5,0) = some P593L2114S5O0.box := by decide +kernel
theorem sourceP593L2117S0O0 : source (593,2117,0,0) = some P593L2117S0O0.box := by decide +kernel
theorem sourceP593L2117S1O0 : source (593,2117,1,0) = some P593L2117S1O0.box := by decide +kernel
theorem sourceP593L2121S0O0 : source (593,2121,0,0) = some P593L2121S0O0.box := by decide +kernel
theorem sourceP593L2121S1O0 : source (593,2121,1,0) = some P593L2121S1O0.box := by decide +kernel
theorem sourceP593L2121S2O0 : source (593,2121,2,0) = some P593L2121S2O0.box := by decide +kernel
theorem sourceP593L2121S3O0 : source (593,2121,3,0) = some P593L2121S3O0.box := by decide +kernel
theorem sourceP593L2121S4O0 : source (593,2121,4,0) = some P593L2121S4O0.box := by decide +kernel
theorem sourceP593L2125S0O0 : source (593,2125,0,0) = some P593L2125S0O0.box := by decide +kernel
theorem sourceP593L2125S1O0 : source (593,2125,1,0) = some P593L2125S1O0.box := by decide +kernel
theorem sourceP593L2125S2O0 : source (593,2125,2,0) = some P593L2125S2O0.box := by decide +kernel
theorem sourceP593L2125S4O0 : source (593,2125,4,0) = some P593L2125S4O0.box := by decide +kernel
theorem sourceP593L2162S0O0 : source (593,2162,0,0) = some P593L2162S0O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (593,2114,2,0) ∨ k = (593,2114,3,0) ∨ k = (593,2114,4,0) ∨ k = (593,2114,5,0) ∨ k = (593,2117,0,0) ∨ k = (593,2117,1,0) ∨ k = (593,2121,0,0) ∨ k = (593,2121,1,0) ∨ k = (593,2121,2,0) ∨ k = (593,2121,3,0) ∨ k = (593,2121,4,0) ∨ k = (593,2125,0,0) ∨ k = (593,2125,1,0) ∨ k = (593,2125,2,0) ∨ k = (593,2125,4,0) ∨ k = (593,2162,0,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0593.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P593L2114S2O0.box = b := Option.some.inj (sourceP593L2114S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0593Block0007.rowP593L2114S2O0 p w inside
  · subst k
    have same : P593L2114S3O0.box = b := Option.some.inj (sourceP593L2114S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0593Block0007.rowP593L2114S3O0 p w inside
  · subst k
    have same : P593L2114S4O0.box = b := Option.some.inj (sourceP593L2114S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0593Block0007.rowP593L2114S4O0 p w inside
  · subst k
    have same : P593L2114S5O0.box = b := Option.some.inj (sourceP593L2114S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0593Block0007.rowP593L2114S5O0 p w inside
  · subst k
    have same : P593L2117S0O0.box = b := Option.some.inj (sourceP593L2117S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0593Block0007.rowP593L2117S0O0 p w inside
  · subst k
    have same : P593L2117S1O0.box = b := Option.some.inj (sourceP593L2117S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0593Block0007.rowP593L2117S1O0 p w inside
  · subst k
    have same : P593L2121S0O0.box = b := Option.some.inj (sourceP593L2121S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0593Block0007.rowP593L2121S0O0 p w inside
  · subst k
    have same : P593L2121S1O0.box = b := Option.some.inj (sourceP593L2121S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0593Block0007.rowP593L2121S1O0 p w inside
  · subst k
    have same : P593L2121S2O0.box = b := Option.some.inj (sourceP593L2121S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0593Block0007.rowP593L2121S2O0 p w inside
  · subst k
    have same : P593L2121S3O0.box = b := Option.some.inj (sourceP593L2121S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0593Block0007.rowP593L2121S3O0 p w inside
  · subst k
    have same : P593L2121S4O0.box = b := Option.some.inj (sourceP593L2121S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0593Block0007.rowP593L2121S4O0 p w inside
  · subst k
    have same : P593L2125S0O0.box = b := Option.some.inj (sourceP593L2125S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0593Block0007.rowP593L2125S0O0 p w inside
  · subst k
    have same : P593L2125S1O0.box = b := Option.some.inj (sourceP593L2125S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0593Block0007.rowP593L2125S1O0 p w inside
  · subst k
    have same : P593L2125S2O0.box = b := Option.some.inj (sourceP593L2125S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0593Block0007.rowP593L2125S2O0 p w inside
  · subst k
    have same : P593L2125S4O0.box = b := Option.some.inj (sourceP593L2125S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0593Block0007.rowP593L2125S4O0 p w inside
  · subst k
    have same : P593L2162S0O0.box = b := Option.some.inj (sourceP593L2162S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0593Block0007.rowP593L2162S0O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0593Block0007
