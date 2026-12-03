import Cloud.Route.Crop.AppliedLinksPart0527Block0056
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0527Block0056
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((527,4961,1,0),P527L4961S1O0.box),((527,4961,2,0),P527L4961S2O0.box),((527,4961,3,0),P527L4961S3O0.box),((527,4961,4,0),P527L4961S4O0.box),((527,4961,5,0),P527L4961S5O0.box),((527,4961,6,0),P527L4961S6O0.box),((527,4961,7,0),P527L4961S7O0.box),((527,4961,8,0),P527L4961S8O0.box),((527,4961,9,0),P527L4961S9O0.box),((527,4961,10,0),P527L4961S10O0.box),((527,4961,11,0),P527L4961S11O0.box),((527,4973,1,0),P527L4973S1O0.box),((527,4991,0,0),P527L4991S0O0.box),((527,4991,1,0),P527L4991S1O0.box),((527,4991,2,0),P527L4991S2O0.box),((527,5013,0,0),P527L5013S0O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP527L4961S1O0 : source (527,4961,1,0) = some P527L4961S1O0.box := by decide +kernel
theorem sourceP527L4961S2O0 : source (527,4961,2,0) = some P527L4961S2O0.box := by decide +kernel
theorem sourceP527L4961S3O0 : source (527,4961,3,0) = some P527L4961S3O0.box := by decide +kernel
theorem sourceP527L4961S4O0 : source (527,4961,4,0) = some P527L4961S4O0.box := by decide +kernel
theorem sourceP527L4961S5O0 : source (527,4961,5,0) = some P527L4961S5O0.box := by decide +kernel
theorem sourceP527L4961S6O0 : source (527,4961,6,0) = some P527L4961S6O0.box := by decide +kernel
theorem sourceP527L4961S7O0 : source (527,4961,7,0) = some P527L4961S7O0.box := by decide +kernel
theorem sourceP527L4961S8O0 : source (527,4961,8,0) = some P527L4961S8O0.box := by decide +kernel
theorem sourceP527L4961S9O0 : source (527,4961,9,0) = some P527L4961S9O0.box := by decide +kernel
theorem sourceP527L4961S10O0 : source (527,4961,10,0) = some P527L4961S10O0.box := by decide +kernel
theorem sourceP527L4961S11O0 : source (527,4961,11,0) = some P527L4961S11O0.box := by decide +kernel
theorem sourceP527L4973S1O0 : source (527,4973,1,0) = some P527L4973S1O0.box := by decide +kernel
theorem sourceP527L4991S0O0 : source (527,4991,0,0) = some P527L4991S0O0.box := by decide +kernel
theorem sourceP527L4991S1O0 : source (527,4991,1,0) = some P527L4991S1O0.box := by decide +kernel
theorem sourceP527L4991S2O0 : source (527,4991,2,0) = some P527L4991S2O0.box := by decide +kernel
theorem sourceP527L5013S0O0 : source (527,5013,0,0) = some P527L5013S0O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (527,4961,1,0) ∨ k = (527,4961,2,0) ∨ k = (527,4961,3,0) ∨ k = (527,4961,4,0) ∨ k = (527,4961,5,0) ∨ k = (527,4961,6,0) ∨ k = (527,4961,7,0) ∨ k = (527,4961,8,0) ∨ k = (527,4961,9,0) ∨ k = (527,4961,10,0) ∨ k = (527,4961,11,0) ∨ k = (527,4973,1,0) ∨ k = (527,4991,0,0) ∨ k = (527,4991,1,0) ∨ k = (527,4991,2,0) ∨ k = (527,5013,0,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0527.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P527L4961S1O0.box = b := Option.some.inj (sourceP527L4961S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0056.rowP527L4961S1O0 p w inside
  · subst k
    have same : P527L4961S2O0.box = b := Option.some.inj (sourceP527L4961S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0056.rowP527L4961S2O0 p w inside
  · subst k
    have same : P527L4961S3O0.box = b := Option.some.inj (sourceP527L4961S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0056.rowP527L4961S3O0 p w inside
  · subst k
    have same : P527L4961S4O0.box = b := Option.some.inj (sourceP527L4961S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0056.rowP527L4961S4O0 p w inside
  · subst k
    have same : P527L4961S5O0.box = b := Option.some.inj (sourceP527L4961S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0056.rowP527L4961S5O0 p w inside
  · subst k
    have same : P527L4961S6O0.box = b := Option.some.inj (sourceP527L4961S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0056.rowP527L4961S6O0 p w inside
  · subst k
    have same : P527L4961S7O0.box = b := Option.some.inj (sourceP527L4961S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0056.rowP527L4961S7O0 p w inside
  · subst k
    have same : P527L4961S8O0.box = b := Option.some.inj (sourceP527L4961S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0056.rowP527L4961S8O0 p w inside
  · subst k
    have same : P527L4961S9O0.box = b := Option.some.inj (sourceP527L4961S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0056.rowP527L4961S9O0 p w inside
  · subst k
    have same : P527L4961S10O0.box = b := Option.some.inj (sourceP527L4961S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0056.rowP527L4961S10O0 p w inside
  · subst k
    have same : P527L4961S11O0.box = b := Option.some.inj (sourceP527L4961S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0056.rowP527L4961S11O0 p w inside
  · subst k
    have same : P527L4973S1O0.box = b := Option.some.inj (sourceP527L4973S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0056.rowP527L4973S1O0 p w inside
  · subst k
    have same : P527L4991S0O0.box = b := Option.some.inj (sourceP527L4991S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0056.rowP527L4991S0O0 p w inside
  · subst k
    have same : P527L4991S1O0.box = b := Option.some.inj (sourceP527L4991S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0056.rowP527L4991S1O0 p w inside
  · subst k
    have same : P527L4991S2O0.box = b := Option.some.inj (sourceP527L4991S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0056.rowP527L4991S2O0 p w inside
  · subst k
    have same : P527L5013S0O0.box = b := Option.some.inj (sourceP527L5013S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0056.rowP527L5013S0O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0527Block0056
