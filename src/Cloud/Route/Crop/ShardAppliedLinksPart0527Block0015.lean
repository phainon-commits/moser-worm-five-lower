import Cloud.Route.Crop.AppliedLinksPart0527Block0015
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0527Block0015
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((527,1333,1,0),P527L1333S1O0.box),((527,1333,2,0),P527L1333S2O0.box),((527,1333,3,0),P527L1333S3O0.box),((527,1333,4,0),P527L1333S4O0.box),((527,1384,0,0),P527L1384S0O0.box),((527,1384,1,0),P527L1384S1O0.box),((527,1439,0,0),P527L1439S0O0.box),((527,1439,2,0),P527L1439S2O0.box),((527,1439,3,0),P527L1439S3O0.box),((527,1439,4,0),P527L1439S4O0.box),((527,1439,7,0),P527L1439S7O0.box),((527,1439,8,0),P527L1439S8O0.box),((527,1439,9,0),P527L1439S9O0.box),((527,1439,10,0),P527L1439S10O0.box),((527,1644,0,0),P527L1644S0O0.box),((527,1748,0,0),P527L1748S0O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP527L1333S1O0 : source (527,1333,1,0) = some P527L1333S1O0.box := by decide +kernel
theorem sourceP527L1333S2O0 : source (527,1333,2,0) = some P527L1333S2O0.box := by decide +kernel
theorem sourceP527L1333S3O0 : source (527,1333,3,0) = some P527L1333S3O0.box := by decide +kernel
theorem sourceP527L1333S4O0 : source (527,1333,4,0) = some P527L1333S4O0.box := by decide +kernel
theorem sourceP527L1384S0O0 : source (527,1384,0,0) = some P527L1384S0O0.box := by decide +kernel
theorem sourceP527L1384S1O0 : source (527,1384,1,0) = some P527L1384S1O0.box := by decide +kernel
theorem sourceP527L1439S0O0 : source (527,1439,0,0) = some P527L1439S0O0.box := by decide +kernel
theorem sourceP527L1439S2O0 : source (527,1439,2,0) = some P527L1439S2O0.box := by decide +kernel
theorem sourceP527L1439S3O0 : source (527,1439,3,0) = some P527L1439S3O0.box := by decide +kernel
theorem sourceP527L1439S4O0 : source (527,1439,4,0) = some P527L1439S4O0.box := by decide +kernel
theorem sourceP527L1439S7O0 : source (527,1439,7,0) = some P527L1439S7O0.box := by decide +kernel
theorem sourceP527L1439S8O0 : source (527,1439,8,0) = some P527L1439S8O0.box := by decide +kernel
theorem sourceP527L1439S9O0 : source (527,1439,9,0) = some P527L1439S9O0.box := by decide +kernel
theorem sourceP527L1439S10O0 : source (527,1439,10,0) = some P527L1439S10O0.box := by decide +kernel
theorem sourceP527L1644S0O0 : source (527,1644,0,0) = some P527L1644S0O0.box := by decide +kernel
theorem sourceP527L1748S0O0 : source (527,1748,0,0) = some P527L1748S0O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (527,1333,1,0) ∨ k = (527,1333,2,0) ∨ k = (527,1333,3,0) ∨ k = (527,1333,4,0) ∨ k = (527,1384,0,0) ∨ k = (527,1384,1,0) ∨ k = (527,1439,0,0) ∨ k = (527,1439,2,0) ∨ k = (527,1439,3,0) ∨ k = (527,1439,4,0) ∨ k = (527,1439,7,0) ∨ k = (527,1439,8,0) ∨ k = (527,1439,9,0) ∨ k = (527,1439,10,0) ∨ k = (527,1644,0,0) ∨ k = (527,1748,0,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0527.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P527L1333S1O0.box = b := Option.some.inj (sourceP527L1333S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0015.rowP527L1333S1O0 p w inside
  · subst k
    have same : P527L1333S2O0.box = b := Option.some.inj (sourceP527L1333S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0015.rowP527L1333S2O0 p w inside
  · subst k
    have same : P527L1333S3O0.box = b := Option.some.inj (sourceP527L1333S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0015.rowP527L1333S3O0 p w inside
  · subst k
    have same : P527L1333S4O0.box = b := Option.some.inj (sourceP527L1333S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0015.rowP527L1333S4O0 p w inside
  · subst k
    have same : P527L1384S0O0.box = b := Option.some.inj (sourceP527L1384S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0015.rowP527L1384S0O0 p w inside
  · subst k
    have same : P527L1384S1O0.box = b := Option.some.inj (sourceP527L1384S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0015.rowP527L1384S1O0 p w inside
  · subst k
    have same : P527L1439S0O0.box = b := Option.some.inj (sourceP527L1439S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0015.rowP527L1439S0O0 p w inside
  · subst k
    have same : P527L1439S2O0.box = b := Option.some.inj (sourceP527L1439S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0015.rowP527L1439S2O0 p w inside
  · subst k
    have same : P527L1439S3O0.box = b := Option.some.inj (sourceP527L1439S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0015.rowP527L1439S3O0 p w inside
  · subst k
    have same : P527L1439S4O0.box = b := Option.some.inj (sourceP527L1439S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0015.rowP527L1439S4O0 p w inside
  · subst k
    have same : P527L1439S7O0.box = b := Option.some.inj (sourceP527L1439S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0015.rowP527L1439S7O0 p w inside
  · subst k
    have same : P527L1439S8O0.box = b := Option.some.inj (sourceP527L1439S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0015.rowP527L1439S8O0 p w inside
  · subst k
    have same : P527L1439S9O0.box = b := Option.some.inj (sourceP527L1439S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0015.rowP527L1439S9O0 p w inside
  · subst k
    have same : P527L1439S10O0.box = b := Option.some.inj (sourceP527L1439S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0015.rowP527L1439S10O0 p w inside
  · subst k
    have same : P527L1644S0O0.box = b := Option.some.inj (sourceP527L1644S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0015.rowP527L1644S0O0 p w inside
  · subst k
    have same : P527L1748S0O0.box = b := Option.some.inj (sourceP527L1748S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0015.rowP527L1748S0O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0527Block0015
