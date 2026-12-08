import Cloud.Route.Crop.AppliedLinksPart0527Block0022
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0527Block0022
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((527,2273,0,0),P527L2273S0O0.box),((527,2273,1,0),P527L2273S1O0.box),((527,2273,2,0),P527L2273S2O0.box),((527,2273,3,0),P527L2273S3O0.box),((527,2273,4,0),P527L2273S4O0.box),((527,2273,5,0),P527L2273S5O0.box),((527,2273,6,0),P527L2273S6O0.box),((527,2273,7,0),P527L2273S7O0.box),((527,2273,8,0),P527L2273S8O0.box),((527,2279,0,0),P527L2279S0O0.box),((527,2279,1,0),P527L2279S1O0.box),((527,2292,1,0),P527L2292S1O0.box),((527,2292,4,0),P527L2292S4O0.box),((527,2292,5,0),P527L2292S5O0.box),((527,2292,7,0),P527L2292S7O0.box),((527,2292,9,0),P527L2292S9O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP527L2273S0O0 : source (527,2273,0,0) = some P527L2273S0O0.box := by decide +kernel
theorem sourceP527L2273S1O0 : source (527,2273,1,0) = some P527L2273S1O0.box := by decide +kernel
theorem sourceP527L2273S2O0 : source (527,2273,2,0) = some P527L2273S2O0.box := by decide +kernel
theorem sourceP527L2273S3O0 : source (527,2273,3,0) = some P527L2273S3O0.box := by decide +kernel
theorem sourceP527L2273S4O0 : source (527,2273,4,0) = some P527L2273S4O0.box := by decide +kernel
theorem sourceP527L2273S5O0 : source (527,2273,5,0) = some P527L2273S5O0.box := by decide +kernel
theorem sourceP527L2273S6O0 : source (527,2273,6,0) = some P527L2273S6O0.box := by decide +kernel
theorem sourceP527L2273S7O0 : source (527,2273,7,0) = some P527L2273S7O0.box := by decide +kernel
theorem sourceP527L2273S8O0 : source (527,2273,8,0) = some P527L2273S8O0.box := by decide +kernel
theorem sourceP527L2279S0O0 : source (527,2279,0,0) = some P527L2279S0O0.box := by decide +kernel
theorem sourceP527L2279S1O0 : source (527,2279,1,0) = some P527L2279S1O0.box := by decide +kernel
theorem sourceP527L2292S1O0 : source (527,2292,1,0) = some P527L2292S1O0.box := by decide +kernel
theorem sourceP527L2292S4O0 : source (527,2292,4,0) = some P527L2292S4O0.box := by decide +kernel
theorem sourceP527L2292S5O0 : source (527,2292,5,0) = some P527L2292S5O0.box := by decide +kernel
theorem sourceP527L2292S7O0 : source (527,2292,7,0) = some P527L2292S7O0.box := by decide +kernel
theorem sourceP527L2292S9O0 : source (527,2292,9,0) = some P527L2292S9O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (527,2273,0,0) ∨ k = (527,2273,1,0) ∨ k = (527,2273,2,0) ∨ k = (527,2273,3,0) ∨ k = (527,2273,4,0) ∨ k = (527,2273,5,0) ∨ k = (527,2273,6,0) ∨ k = (527,2273,7,0) ∨ k = (527,2273,8,0) ∨ k = (527,2279,0,0) ∨ k = (527,2279,1,0) ∨ k = (527,2292,1,0) ∨ k = (527,2292,4,0) ∨ k = (527,2292,5,0) ∨ k = (527,2292,7,0) ∨ k = (527,2292,9,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0527.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P527L2273S0O0.box = b := Option.some.inj (sourceP527L2273S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0022.rowP527L2273S0O0 p w inside
  · subst k
    have same : P527L2273S1O0.box = b := Option.some.inj (sourceP527L2273S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0022.rowP527L2273S1O0 p w inside
  · subst k
    have same : P527L2273S2O0.box = b := Option.some.inj (sourceP527L2273S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0022.rowP527L2273S2O0 p w inside
  · subst k
    have same : P527L2273S3O0.box = b := Option.some.inj (sourceP527L2273S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0022.rowP527L2273S3O0 p w inside
  · subst k
    have same : P527L2273S4O0.box = b := Option.some.inj (sourceP527L2273S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0022.rowP527L2273S4O0 p w inside
  · subst k
    have same : P527L2273S5O0.box = b := Option.some.inj (sourceP527L2273S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0022.rowP527L2273S5O0 p w inside
  · subst k
    have same : P527L2273S6O0.box = b := Option.some.inj (sourceP527L2273S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0022.rowP527L2273S6O0 p w inside
  · subst k
    have same : P527L2273S7O0.box = b := Option.some.inj (sourceP527L2273S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0022.rowP527L2273S7O0 p w inside
  · subst k
    have same : P527L2273S8O0.box = b := Option.some.inj (sourceP527L2273S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0022.rowP527L2273S8O0 p w inside
  · subst k
    have same : P527L2279S0O0.box = b := Option.some.inj (sourceP527L2279S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0022.rowP527L2279S0O0 p w inside
  · subst k
    have same : P527L2279S1O0.box = b := Option.some.inj (sourceP527L2279S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0022.rowP527L2279S1O0 p w inside
  · subst k
    have same : P527L2292S1O0.box = b := Option.some.inj (sourceP527L2292S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0022.rowP527L2292S1O0 p w inside
  · subst k
    have same : P527L2292S4O0.box = b := Option.some.inj (sourceP527L2292S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0022.rowP527L2292S4O0 p w inside
  · subst k
    have same : P527L2292S5O0.box = b := Option.some.inj (sourceP527L2292S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0022.rowP527L2292S5O0 p w inside
  · subst k
    have same : P527L2292S7O0.box = b := Option.some.inj (sourceP527L2292S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0022.rowP527L2292S7O0 p w inside
  · subst k
    have same : P527L2292S9O0.box = b := Option.some.inj (sourceP527L2292S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0022.rowP527L2292S9O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0527Block0022
