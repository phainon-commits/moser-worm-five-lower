import Cloud.Route.Crop.AppliedLinksPart0753Block0001
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0753Block0001
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((753,190,11,0),P753L190S11O0.box),((753,298,0,0),P753L298S0O0.box),((753,298,1,0),P753L298S1O0.box),((753,298,2,0),P753L298S2O0.box),((753,298,3,0),P753L298S3O0.box),((753,298,4,0),P753L298S4O0.box),((753,298,5,0),P753L298S5O0.box),((753,298,6,0),P753L298S6O0.box),((753,298,7,0),P753L298S7O0.box),((753,298,8,0),P753L298S8O0.box),((753,298,9,0),P753L298S9O0.box),((753,298,10,0),P753L298S10O0.box),((753,298,11,0),P753L298S11O0.box),((753,298,12,0),P753L298S12O0.box),((753,298,13,0),P753L298S13O0.box),((753,298,14,0),P753L298S14O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP753L190S11O0 : source (753,190,11,0) = some P753L190S11O0.box := by decide +kernel
theorem sourceP753L298S0O0 : source (753,298,0,0) = some P753L298S0O0.box := by decide +kernel
theorem sourceP753L298S1O0 : source (753,298,1,0) = some P753L298S1O0.box := by decide +kernel
theorem sourceP753L298S2O0 : source (753,298,2,0) = some P753L298S2O0.box := by decide +kernel
theorem sourceP753L298S3O0 : source (753,298,3,0) = some P753L298S3O0.box := by decide +kernel
theorem sourceP753L298S4O0 : source (753,298,4,0) = some P753L298S4O0.box := by decide +kernel
theorem sourceP753L298S5O0 : source (753,298,5,0) = some P753L298S5O0.box := by decide +kernel
theorem sourceP753L298S6O0 : source (753,298,6,0) = some P753L298S6O0.box := by decide +kernel
theorem sourceP753L298S7O0 : source (753,298,7,0) = some P753L298S7O0.box := by decide +kernel
theorem sourceP753L298S8O0 : source (753,298,8,0) = some P753L298S8O0.box := by decide +kernel
theorem sourceP753L298S9O0 : source (753,298,9,0) = some P753L298S9O0.box := by decide +kernel
theorem sourceP753L298S10O0 : source (753,298,10,0) = some P753L298S10O0.box := by decide +kernel
theorem sourceP753L298S11O0 : source (753,298,11,0) = some P753L298S11O0.box := by decide +kernel
theorem sourceP753L298S12O0 : source (753,298,12,0) = some P753L298S12O0.box := by decide +kernel
theorem sourceP753L298S13O0 : source (753,298,13,0) = some P753L298S13O0.box := by decide +kernel
theorem sourceP753L298S14O0 : source (753,298,14,0) = some P753L298S14O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (753,190,11,0) ∨ k = (753,298,0,0) ∨ k = (753,298,1,0) ∨ k = (753,298,2,0) ∨ k = (753,298,3,0) ∨ k = (753,298,4,0) ∨ k = (753,298,5,0) ∨ k = (753,298,6,0) ∨ k = (753,298,7,0) ∨ k = (753,298,8,0) ∨ k = (753,298,9,0) ∨ k = (753,298,10,0) ∨ k = (753,298,11,0) ∨ k = (753,298,12,0) ∨ k = (753,298,13,0) ∨ k = (753,298,14,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0753.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P753L190S11O0.box = b := Option.some.inj (sourceP753L190S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0753Block0001.rowP753L190S11O0 p w inside
  · subst k
    have same : P753L298S0O0.box = b := Option.some.inj (sourceP753L298S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0753Block0001.rowP753L298S0O0 p w inside
  · subst k
    have same : P753L298S1O0.box = b := Option.some.inj (sourceP753L298S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0753Block0001.rowP753L298S1O0 p w inside
  · subst k
    have same : P753L298S2O0.box = b := Option.some.inj (sourceP753L298S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0753Block0001.rowP753L298S2O0 p w inside
  · subst k
    have same : P753L298S3O0.box = b := Option.some.inj (sourceP753L298S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0753Block0001.rowP753L298S3O0 p w inside
  · subst k
    have same : P753L298S4O0.box = b := Option.some.inj (sourceP753L298S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0753Block0001.rowP753L298S4O0 p w inside
  · subst k
    have same : P753L298S5O0.box = b := Option.some.inj (sourceP753L298S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0753Block0001.rowP753L298S5O0 p w inside
  · subst k
    have same : P753L298S6O0.box = b := Option.some.inj (sourceP753L298S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0753Block0001.rowP753L298S6O0 p w inside
  · subst k
    have same : P753L298S7O0.box = b := Option.some.inj (sourceP753L298S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0753Block0001.rowP753L298S7O0 p w inside
  · subst k
    have same : P753L298S8O0.box = b := Option.some.inj (sourceP753L298S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0753Block0001.rowP753L298S8O0 p w inside
  · subst k
    have same : P753L298S9O0.box = b := Option.some.inj (sourceP753L298S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0753Block0001.rowP753L298S9O0 p w inside
  · subst k
    have same : P753L298S10O0.box = b := Option.some.inj (sourceP753L298S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0753Block0001.rowP753L298S10O0 p w inside
  · subst k
    have same : P753L298S11O0.box = b := Option.some.inj (sourceP753L298S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0753Block0001.rowP753L298S11O0 p w inside
  · subst k
    have same : P753L298S12O0.box = b := Option.some.inj (sourceP753L298S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0753Block0001.rowP753L298S12O0 p w inside
  · subst k
    have same : P753L298S13O0.box = b := Option.some.inj (sourceP753L298S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0753Block0001.rowP753L298S13O0 p w inside
  · subst k
    have same : P753L298S14O0.box = b := Option.some.inj (sourceP753L298S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0753Block0001.rowP753L298S14O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0753Block0001
