import Cloud.Route.Crop.AppliedLinksPart0527Block0026
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0527Block0026
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((527,2385,13,0),P527L2385S13O0.box),((527,2385,15,0),P527L2385S15O0.box),((527,2385,25,0),P527L2385S25O0.box),((527,2423,0,0),P527L2423S0O0.box),((527,2423,2,0),P527L2423S2O0.box),((527,2423,3,0),P527L2423S3O0.box),((527,2427,1,0),P527L2427S1O0.box),((527,2427,2,0),P527L2427S2O0.box),((527,2427,3,0),P527L2427S3O0.box),((527,2428,0,0),P527L2428S0O0.box),((527,2428,4,0),P527L2428S4O0.box),((527,2439,5,0),P527L2439S5O0.box),((527,2442,2,0),P527L2442S2O0.box),((527,2445,1,0),P527L2445S1O0.box),((527,2445,2,0),P527L2445S2O0.box),((527,2445,3,0),P527L2445S3O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP527L2385S13O0 : source (527,2385,13,0) = some P527L2385S13O0.box := by decide +kernel
theorem sourceP527L2385S15O0 : source (527,2385,15,0) = some P527L2385S15O0.box := by decide +kernel
theorem sourceP527L2385S25O0 : source (527,2385,25,0) = some P527L2385S25O0.box := by decide +kernel
theorem sourceP527L2423S0O0 : source (527,2423,0,0) = some P527L2423S0O0.box := by decide +kernel
theorem sourceP527L2423S2O0 : source (527,2423,2,0) = some P527L2423S2O0.box := by decide +kernel
theorem sourceP527L2423S3O0 : source (527,2423,3,0) = some P527L2423S3O0.box := by decide +kernel
theorem sourceP527L2427S1O0 : source (527,2427,1,0) = some P527L2427S1O0.box := by decide +kernel
theorem sourceP527L2427S2O0 : source (527,2427,2,0) = some P527L2427S2O0.box := by decide +kernel
theorem sourceP527L2427S3O0 : source (527,2427,3,0) = some P527L2427S3O0.box := by decide +kernel
theorem sourceP527L2428S0O0 : source (527,2428,0,0) = some P527L2428S0O0.box := by decide +kernel
theorem sourceP527L2428S4O0 : source (527,2428,4,0) = some P527L2428S4O0.box := by decide +kernel
theorem sourceP527L2439S5O0 : source (527,2439,5,0) = some P527L2439S5O0.box := by decide +kernel
theorem sourceP527L2442S2O0 : source (527,2442,2,0) = some P527L2442S2O0.box := by decide +kernel
theorem sourceP527L2445S1O0 : source (527,2445,1,0) = some P527L2445S1O0.box := by decide +kernel
theorem sourceP527L2445S2O0 : source (527,2445,2,0) = some P527L2445S2O0.box := by decide +kernel
theorem sourceP527L2445S3O0 : source (527,2445,3,0) = some P527L2445S3O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (527,2385,13,0) ∨ k = (527,2385,15,0) ∨ k = (527,2385,25,0) ∨ k = (527,2423,0,0) ∨ k = (527,2423,2,0) ∨ k = (527,2423,3,0) ∨ k = (527,2427,1,0) ∨ k = (527,2427,2,0) ∨ k = (527,2427,3,0) ∨ k = (527,2428,0,0) ∨ k = (527,2428,4,0) ∨ k = (527,2439,5,0) ∨ k = (527,2442,2,0) ∨ k = (527,2445,1,0) ∨ k = (527,2445,2,0) ∨ k = (527,2445,3,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0527.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P527L2385S13O0.box = b := Option.some.inj (sourceP527L2385S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0026.rowP527L2385S13O0 p w inside
  · subst k
    have same : P527L2385S15O0.box = b := Option.some.inj (sourceP527L2385S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0026.rowP527L2385S15O0 p w inside
  · subst k
    have same : P527L2385S25O0.box = b := Option.some.inj (sourceP527L2385S25O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0026.rowP527L2385S25O0 p w inside
  · subst k
    have same : P527L2423S0O0.box = b := Option.some.inj (sourceP527L2423S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0026.rowP527L2423S0O0 p w inside
  · subst k
    have same : P527L2423S2O0.box = b := Option.some.inj (sourceP527L2423S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0026.rowP527L2423S2O0 p w inside
  · subst k
    have same : P527L2423S3O0.box = b := Option.some.inj (sourceP527L2423S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0026.rowP527L2423S3O0 p w inside
  · subst k
    have same : P527L2427S1O0.box = b := Option.some.inj (sourceP527L2427S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0026.rowP527L2427S1O0 p w inside
  · subst k
    have same : P527L2427S2O0.box = b := Option.some.inj (sourceP527L2427S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0026.rowP527L2427S2O0 p w inside
  · subst k
    have same : P527L2427S3O0.box = b := Option.some.inj (sourceP527L2427S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0026.rowP527L2427S3O0 p w inside
  · subst k
    have same : P527L2428S0O0.box = b := Option.some.inj (sourceP527L2428S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0026.rowP527L2428S0O0 p w inside
  · subst k
    have same : P527L2428S4O0.box = b := Option.some.inj (sourceP527L2428S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0026.rowP527L2428S4O0 p w inside
  · subst k
    have same : P527L2439S5O0.box = b := Option.some.inj (sourceP527L2439S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0026.rowP527L2439S5O0 p w inside
  · subst k
    have same : P527L2442S2O0.box = b := Option.some.inj (sourceP527L2442S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0026.rowP527L2442S2O0 p w inside
  · subst k
    have same : P527L2445S1O0.box = b := Option.some.inj (sourceP527L2445S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0026.rowP527L2445S1O0 p w inside
  · subst k
    have same : P527L2445S2O0.box = b := Option.some.inj (sourceP527L2445S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0026.rowP527L2445S2O0 p w inside
  · subst k
    have same : P527L2445S3O0.box = b := Option.some.inj (sourceP527L2445S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0026.rowP527L2445S3O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0527Block0026
