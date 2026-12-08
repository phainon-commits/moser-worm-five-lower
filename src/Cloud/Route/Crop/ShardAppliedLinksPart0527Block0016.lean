import Cloud.Route.Crop.AppliedLinksPart0527Block0016
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0527Block0016
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((527,1748,1,0),P527L1748S1O0.box),((527,2111,0,0),P527L2111S0O0.box),((527,2111,1,0),P527L2111S1O0.box),((527,2111,2,0),P527L2111S2O0.box),((527,2111,3,0),P527L2111S3O0.box),((527,2111,4,0),P527L2111S4O0.box),((527,2111,5,0),P527L2111S5O0.box),((527,2111,6,0),P527L2111S6O0.box),((527,2111,7,0),P527L2111S7O0.box),((527,2111,8,0),P527L2111S8O0.box),((527,2111,9,0),P527L2111S9O0.box),((527,2111,10,0),P527L2111S10O0.box),((527,2168,0,0),P527L2168S0O0.box),((527,2168,1,0),P527L2168S1O0.box),((527,2179,0,0),P527L2179S0O0.box),((527,2179,1,0),P527L2179S1O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP527L1748S1O0 : source (527,1748,1,0) = some P527L1748S1O0.box := by decide +kernel
theorem sourceP527L2111S0O0 : source (527,2111,0,0) = some P527L2111S0O0.box := by decide +kernel
theorem sourceP527L2111S1O0 : source (527,2111,1,0) = some P527L2111S1O0.box := by decide +kernel
theorem sourceP527L2111S2O0 : source (527,2111,2,0) = some P527L2111S2O0.box := by decide +kernel
theorem sourceP527L2111S3O0 : source (527,2111,3,0) = some P527L2111S3O0.box := by decide +kernel
theorem sourceP527L2111S4O0 : source (527,2111,4,0) = some P527L2111S4O0.box := by decide +kernel
theorem sourceP527L2111S5O0 : source (527,2111,5,0) = some P527L2111S5O0.box := by decide +kernel
theorem sourceP527L2111S6O0 : source (527,2111,6,0) = some P527L2111S6O0.box := by decide +kernel
theorem sourceP527L2111S7O0 : source (527,2111,7,0) = some P527L2111S7O0.box := by decide +kernel
theorem sourceP527L2111S8O0 : source (527,2111,8,0) = some P527L2111S8O0.box := by decide +kernel
theorem sourceP527L2111S9O0 : source (527,2111,9,0) = some P527L2111S9O0.box := by decide +kernel
theorem sourceP527L2111S10O0 : source (527,2111,10,0) = some P527L2111S10O0.box := by decide +kernel
theorem sourceP527L2168S0O0 : source (527,2168,0,0) = some P527L2168S0O0.box := by decide +kernel
theorem sourceP527L2168S1O0 : source (527,2168,1,0) = some P527L2168S1O0.box := by decide +kernel
theorem sourceP527L2179S0O0 : source (527,2179,0,0) = some P527L2179S0O0.box := by decide +kernel
theorem sourceP527L2179S1O0 : source (527,2179,1,0) = some P527L2179S1O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (527,1748,1,0) ∨ k = (527,2111,0,0) ∨ k = (527,2111,1,0) ∨ k = (527,2111,2,0) ∨ k = (527,2111,3,0) ∨ k = (527,2111,4,0) ∨ k = (527,2111,5,0) ∨ k = (527,2111,6,0) ∨ k = (527,2111,7,0) ∨ k = (527,2111,8,0) ∨ k = (527,2111,9,0) ∨ k = (527,2111,10,0) ∨ k = (527,2168,0,0) ∨ k = (527,2168,1,0) ∨ k = (527,2179,0,0) ∨ k = (527,2179,1,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0527.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P527L1748S1O0.box = b := Option.some.inj (sourceP527L1748S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0016.rowP527L1748S1O0 p w inside
  · subst k
    have same : P527L2111S0O0.box = b := Option.some.inj (sourceP527L2111S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0016.rowP527L2111S0O0 p w inside
  · subst k
    have same : P527L2111S1O0.box = b := Option.some.inj (sourceP527L2111S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0016.rowP527L2111S1O0 p w inside
  · subst k
    have same : P527L2111S2O0.box = b := Option.some.inj (sourceP527L2111S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0016.rowP527L2111S2O0 p w inside
  · subst k
    have same : P527L2111S3O0.box = b := Option.some.inj (sourceP527L2111S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0016.rowP527L2111S3O0 p w inside
  · subst k
    have same : P527L2111S4O0.box = b := Option.some.inj (sourceP527L2111S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0016.rowP527L2111S4O0 p w inside
  · subst k
    have same : P527L2111S5O0.box = b := Option.some.inj (sourceP527L2111S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0016.rowP527L2111S5O0 p w inside
  · subst k
    have same : P527L2111S6O0.box = b := Option.some.inj (sourceP527L2111S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0016.rowP527L2111S6O0 p w inside
  · subst k
    have same : P527L2111S7O0.box = b := Option.some.inj (sourceP527L2111S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0016.rowP527L2111S7O0 p w inside
  · subst k
    have same : P527L2111S8O0.box = b := Option.some.inj (sourceP527L2111S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0016.rowP527L2111S8O0 p w inside
  · subst k
    have same : P527L2111S9O0.box = b := Option.some.inj (sourceP527L2111S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0016.rowP527L2111S9O0 p w inside
  · subst k
    have same : P527L2111S10O0.box = b := Option.some.inj (sourceP527L2111S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0016.rowP527L2111S10O0 p w inside
  · subst k
    have same : P527L2168S0O0.box = b := Option.some.inj (sourceP527L2168S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0016.rowP527L2168S0O0 p w inside
  · subst k
    have same : P527L2168S1O0.box = b := Option.some.inj (sourceP527L2168S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0016.rowP527L2168S1O0 p w inside
  · subst k
    have same : P527L2179S0O0.box = b := Option.some.inj (sourceP527L2179S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0016.rowP527L2179S0O0 p w inside
  · subst k
    have same : P527L2179S1O0.box = b := Option.some.inj (sourceP527L2179S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0016.rowP527L2179S1O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0527Block0016
