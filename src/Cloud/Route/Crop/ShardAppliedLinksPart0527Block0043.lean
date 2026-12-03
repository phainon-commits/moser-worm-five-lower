import Cloud.Route.Crop.AppliedLinksPart0527Block0043
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0527Block0043
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((527,2938,0,0),P527L2938S0O0.box),((527,2938,1,0),P527L2938S1O0.box),((527,2938,2,0),P527L2938S2O0.box),((527,2996,0,0),P527L2996S0O0.box),((527,3001,4,0),P527L3001S4O0.box),((527,3001,8,0),P527L3001S8O0.box),((527,3002,5,0),P527L3002S5O0.box),((527,3021,0,0),P527L3021S0O0.box),((527,3023,2,0),P527L3023S2O0.box),((527,3023,3,0),P527L3023S3O0.box),((527,3023,5,0),P527L3023S5O0.box),((527,3023,8,0),P527L3023S8O0.box),((527,3023,9,0),P527L3023S9O0.box),((527,3023,11,0),P527L3023S11O0.box),((527,3023,12,0),P527L3023S12O0.box),((527,3422,0,0),P527L3422S0O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP527L2938S0O0 : source (527,2938,0,0) = some P527L2938S0O0.box := by decide +kernel
theorem sourceP527L2938S1O0 : source (527,2938,1,0) = some P527L2938S1O0.box := by decide +kernel
theorem sourceP527L2938S2O0 : source (527,2938,2,0) = some P527L2938S2O0.box := by decide +kernel
theorem sourceP527L2996S0O0 : source (527,2996,0,0) = some P527L2996S0O0.box := by decide +kernel
theorem sourceP527L3001S4O0 : source (527,3001,4,0) = some P527L3001S4O0.box := by decide +kernel
theorem sourceP527L3001S8O0 : source (527,3001,8,0) = some P527L3001S8O0.box := by decide +kernel
theorem sourceP527L3002S5O0 : source (527,3002,5,0) = some P527L3002S5O0.box := by decide +kernel
theorem sourceP527L3021S0O0 : source (527,3021,0,0) = some P527L3021S0O0.box := by decide +kernel
theorem sourceP527L3023S2O0 : source (527,3023,2,0) = some P527L3023S2O0.box := by decide +kernel
theorem sourceP527L3023S3O0 : source (527,3023,3,0) = some P527L3023S3O0.box := by decide +kernel
theorem sourceP527L3023S5O0 : source (527,3023,5,0) = some P527L3023S5O0.box := by decide +kernel
theorem sourceP527L3023S8O0 : source (527,3023,8,0) = some P527L3023S8O0.box := by decide +kernel
theorem sourceP527L3023S9O0 : source (527,3023,9,0) = some P527L3023S9O0.box := by decide +kernel
theorem sourceP527L3023S11O0 : source (527,3023,11,0) = some P527L3023S11O0.box := by decide +kernel
theorem sourceP527L3023S12O0 : source (527,3023,12,0) = some P527L3023S12O0.box := by decide +kernel
theorem sourceP527L3422S0O0 : source (527,3422,0,0) = some P527L3422S0O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (527,2938,0,0) ∨ k = (527,2938,1,0) ∨ k = (527,2938,2,0) ∨ k = (527,2996,0,0) ∨ k = (527,3001,4,0) ∨ k = (527,3001,8,0) ∨ k = (527,3002,5,0) ∨ k = (527,3021,0,0) ∨ k = (527,3023,2,0) ∨ k = (527,3023,3,0) ∨ k = (527,3023,5,0) ∨ k = (527,3023,8,0) ∨ k = (527,3023,9,0) ∨ k = (527,3023,11,0) ∨ k = (527,3023,12,0) ∨ k = (527,3422,0,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0527.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P527L2938S0O0.box = b := Option.some.inj (sourceP527L2938S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0043.rowP527L2938S0O0 p w inside
  · subst k
    have same : P527L2938S1O0.box = b := Option.some.inj (sourceP527L2938S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0043.rowP527L2938S1O0 p w inside
  · subst k
    have same : P527L2938S2O0.box = b := Option.some.inj (sourceP527L2938S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0043.rowP527L2938S2O0 p w inside
  · subst k
    have same : P527L2996S0O0.box = b := Option.some.inj (sourceP527L2996S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0043.rowP527L2996S0O0 p w inside
  · subst k
    have same : P527L3001S4O0.box = b := Option.some.inj (sourceP527L3001S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0043.rowP527L3001S4O0 p w inside
  · subst k
    have same : P527L3001S8O0.box = b := Option.some.inj (sourceP527L3001S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0043.rowP527L3001S8O0 p w inside
  · subst k
    have same : P527L3002S5O0.box = b := Option.some.inj (sourceP527L3002S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0043.rowP527L3002S5O0 p w inside
  · subst k
    have same : P527L3021S0O0.box = b := Option.some.inj (sourceP527L3021S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0043.rowP527L3021S0O0 p w inside
  · subst k
    have same : P527L3023S2O0.box = b := Option.some.inj (sourceP527L3023S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0043.rowP527L3023S2O0 p w inside
  · subst k
    have same : P527L3023S3O0.box = b := Option.some.inj (sourceP527L3023S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0043.rowP527L3023S3O0 p w inside
  · subst k
    have same : P527L3023S5O0.box = b := Option.some.inj (sourceP527L3023S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0043.rowP527L3023S5O0 p w inside
  · subst k
    have same : P527L3023S8O0.box = b := Option.some.inj (sourceP527L3023S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0043.rowP527L3023S8O0 p w inside
  · subst k
    have same : P527L3023S9O0.box = b := Option.some.inj (sourceP527L3023S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0043.rowP527L3023S9O0 p w inside
  · subst k
    have same : P527L3023S11O0.box = b := Option.some.inj (sourceP527L3023S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0043.rowP527L3023S11O0 p w inside
  · subst k
    have same : P527L3023S12O0.box = b := Option.some.inj (sourceP527L3023S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0043.rowP527L3023S12O0 p w inside
  · subst k
    have same : P527L3422S0O0.box = b := Option.some.inj (sourceP527L3422S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0043.rowP527L3422S0O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0527Block0043
