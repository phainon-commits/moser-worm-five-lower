import Cloud.Route.Crop.AppliedLinksPart0527Block0036
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0527Block0036
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((527,2635,3,0),P527L2635S3O0.box),((527,2648,0,0),P527L2648S0O0.box),((527,2648,1,0),P527L2648S1O0.box),((527,2648,2,0),P527L2648S2O0.box),((527,2648,4,0),P527L2648S4O0.box),((527,2648,5,0),P527L2648S5O0.box),((527,2648,7,0),P527L2648S7O0.box),((527,2648,8,0),P527L2648S8O0.box),((527,2653,0,0),P527L2653S0O0.box),((527,2653,3,0),P527L2653S3O0.box),((527,2653,8,0),P527L2653S8O0.box),((527,2653,10,0),P527L2653S10O0.box),((527,2656,0,0),P527L2656S0O0.box),((527,2656,1,0),P527L2656S1O0.box),((527,2656,3,0),P527L2656S3O0.box),((527,2656,7,0),P527L2656S7O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP527L2635S3O0 : source (527,2635,3,0) = some P527L2635S3O0.box := by decide +kernel
theorem sourceP527L2648S0O0 : source (527,2648,0,0) = some P527L2648S0O0.box := by decide +kernel
theorem sourceP527L2648S1O0 : source (527,2648,1,0) = some P527L2648S1O0.box := by decide +kernel
theorem sourceP527L2648S2O0 : source (527,2648,2,0) = some P527L2648S2O0.box := by decide +kernel
theorem sourceP527L2648S4O0 : source (527,2648,4,0) = some P527L2648S4O0.box := by decide +kernel
theorem sourceP527L2648S5O0 : source (527,2648,5,0) = some P527L2648S5O0.box := by decide +kernel
theorem sourceP527L2648S7O0 : source (527,2648,7,0) = some P527L2648S7O0.box := by decide +kernel
theorem sourceP527L2648S8O0 : source (527,2648,8,0) = some P527L2648S8O0.box := by decide +kernel
theorem sourceP527L2653S0O0 : source (527,2653,0,0) = some P527L2653S0O0.box := by decide +kernel
theorem sourceP527L2653S3O0 : source (527,2653,3,0) = some P527L2653S3O0.box := by decide +kernel
theorem sourceP527L2653S8O0 : source (527,2653,8,0) = some P527L2653S8O0.box := by decide +kernel
theorem sourceP527L2653S10O0 : source (527,2653,10,0) = some P527L2653S10O0.box := by decide +kernel
theorem sourceP527L2656S0O0 : source (527,2656,0,0) = some P527L2656S0O0.box := by decide +kernel
theorem sourceP527L2656S1O0 : source (527,2656,1,0) = some P527L2656S1O0.box := by decide +kernel
theorem sourceP527L2656S3O0 : source (527,2656,3,0) = some P527L2656S3O0.box := by decide +kernel
theorem sourceP527L2656S7O0 : source (527,2656,7,0) = some P527L2656S7O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (527,2635,3,0) ∨ k = (527,2648,0,0) ∨ k = (527,2648,1,0) ∨ k = (527,2648,2,0) ∨ k = (527,2648,4,0) ∨ k = (527,2648,5,0) ∨ k = (527,2648,7,0) ∨ k = (527,2648,8,0) ∨ k = (527,2653,0,0) ∨ k = (527,2653,3,0) ∨ k = (527,2653,8,0) ∨ k = (527,2653,10,0) ∨ k = (527,2656,0,0) ∨ k = (527,2656,1,0) ∨ k = (527,2656,3,0) ∨ k = (527,2656,7,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0527.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P527L2635S3O0.box = b := Option.some.inj (sourceP527L2635S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0036.rowP527L2635S3O0 p w inside
  · subst k
    have same : P527L2648S0O0.box = b := Option.some.inj (sourceP527L2648S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0036.rowP527L2648S0O0 p w inside
  · subst k
    have same : P527L2648S1O0.box = b := Option.some.inj (sourceP527L2648S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0036.rowP527L2648S1O0 p w inside
  · subst k
    have same : P527L2648S2O0.box = b := Option.some.inj (sourceP527L2648S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0036.rowP527L2648S2O0 p w inside
  · subst k
    have same : P527L2648S4O0.box = b := Option.some.inj (sourceP527L2648S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0036.rowP527L2648S4O0 p w inside
  · subst k
    have same : P527L2648S5O0.box = b := Option.some.inj (sourceP527L2648S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0036.rowP527L2648S5O0 p w inside
  · subst k
    have same : P527L2648S7O0.box = b := Option.some.inj (sourceP527L2648S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0036.rowP527L2648S7O0 p w inside
  · subst k
    have same : P527L2648S8O0.box = b := Option.some.inj (sourceP527L2648S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0036.rowP527L2648S8O0 p w inside
  · subst k
    have same : P527L2653S0O0.box = b := Option.some.inj (sourceP527L2653S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0036.rowP527L2653S0O0 p w inside
  · subst k
    have same : P527L2653S3O0.box = b := Option.some.inj (sourceP527L2653S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0036.rowP527L2653S3O0 p w inside
  · subst k
    have same : P527L2653S8O0.box = b := Option.some.inj (sourceP527L2653S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0036.rowP527L2653S8O0 p w inside
  · subst k
    have same : P527L2653S10O0.box = b := Option.some.inj (sourceP527L2653S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0036.rowP527L2653S10O0 p w inside
  · subst k
    have same : P527L2656S0O0.box = b := Option.some.inj (sourceP527L2656S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0036.rowP527L2656S0O0 p w inside
  · subst k
    have same : P527L2656S1O0.box = b := Option.some.inj (sourceP527L2656S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0036.rowP527L2656S1O0 p w inside
  · subst k
    have same : P527L2656S3O0.box = b := Option.some.inj (sourceP527L2656S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0036.rowP527L2656S3O0 p w inside
  · subst k
    have same : P527L2656S7O0.box = b := Option.some.inj (sourceP527L2656S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0036.rowP527L2656S7O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0527Block0036
