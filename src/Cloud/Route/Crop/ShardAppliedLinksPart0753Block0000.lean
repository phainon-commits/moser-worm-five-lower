import Cloud.Route.Crop.AppliedLinksPart0753Block0000
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0753Block0000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((753,17,0,0),P753L17S0O0.box),((753,17,1,0),P753L17S1O0.box),((753,17,2,0),P753L17S2O0.box),((753,17,3,0),P753L17S3O0.box),((753,17,4,0),P753L17S4O0.box),((753,17,5,0),P753L17S5O0.box),((753,17,6,0),P753L17S6O0.box),((753,17,7,0),P753L17S7O0.box),((753,17,8,0),P753L17S8O0.box),((753,17,9,0),P753L17S9O0.box),((753,17,10,0),P753L17S10O0.box),((753,17,11,0),P753L17S11O0.box),((753,17,12,0),P753L17S12O0.box),((753,17,13,0),P753L17S13O0.box),((753,190,7,0),P753L190S7O0.box),((753,190,10,0),P753L190S10O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP753L17S0O0 : source (753,17,0,0) = some P753L17S0O0.box := by decide +kernel
theorem sourceP753L17S1O0 : source (753,17,1,0) = some P753L17S1O0.box := by decide +kernel
theorem sourceP753L17S2O0 : source (753,17,2,0) = some P753L17S2O0.box := by decide +kernel
theorem sourceP753L17S3O0 : source (753,17,3,0) = some P753L17S3O0.box := by decide +kernel
theorem sourceP753L17S4O0 : source (753,17,4,0) = some P753L17S4O0.box := by decide +kernel
theorem sourceP753L17S5O0 : source (753,17,5,0) = some P753L17S5O0.box := by decide +kernel
theorem sourceP753L17S6O0 : source (753,17,6,0) = some P753L17S6O0.box := by decide +kernel
theorem sourceP753L17S7O0 : source (753,17,7,0) = some P753L17S7O0.box := by decide +kernel
theorem sourceP753L17S8O0 : source (753,17,8,0) = some P753L17S8O0.box := by decide +kernel
theorem sourceP753L17S9O0 : source (753,17,9,0) = some P753L17S9O0.box := by decide +kernel
theorem sourceP753L17S10O0 : source (753,17,10,0) = some P753L17S10O0.box := by decide +kernel
theorem sourceP753L17S11O0 : source (753,17,11,0) = some P753L17S11O0.box := by decide +kernel
theorem sourceP753L17S12O0 : source (753,17,12,0) = some P753L17S12O0.box := by decide +kernel
theorem sourceP753L17S13O0 : source (753,17,13,0) = some P753L17S13O0.box := by decide +kernel
theorem sourceP753L190S7O0 : source (753,190,7,0) = some P753L190S7O0.box := by decide +kernel
theorem sourceP753L190S10O0 : source (753,190,10,0) = some P753L190S10O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (753,17,0,0) ∨ k = (753,17,1,0) ∨ k = (753,17,2,0) ∨ k = (753,17,3,0) ∨ k = (753,17,4,0) ∨ k = (753,17,5,0) ∨ k = (753,17,6,0) ∨ k = (753,17,7,0) ∨ k = (753,17,8,0) ∨ k = (753,17,9,0) ∨ k = (753,17,10,0) ∨ k = (753,17,11,0) ∨ k = (753,17,12,0) ∨ k = (753,17,13,0) ∨ k = (753,190,7,0) ∨ k = (753,190,10,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0753.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P753L17S0O0.box = b := Option.some.inj (sourceP753L17S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0753Block0000.rowP753L17S0O0 p w inside
  · subst k
    have same : P753L17S1O0.box = b := Option.some.inj (sourceP753L17S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0753Block0000.rowP753L17S1O0 p w inside
  · subst k
    have same : P753L17S2O0.box = b := Option.some.inj (sourceP753L17S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0753Block0000.rowP753L17S2O0 p w inside
  · subst k
    have same : P753L17S3O0.box = b := Option.some.inj (sourceP753L17S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0753Block0000.rowP753L17S3O0 p w inside
  · subst k
    have same : P753L17S4O0.box = b := Option.some.inj (sourceP753L17S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0753Block0000.rowP753L17S4O0 p w inside
  · subst k
    have same : P753L17S5O0.box = b := Option.some.inj (sourceP753L17S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0753Block0000.rowP753L17S5O0 p w inside
  · subst k
    have same : P753L17S6O0.box = b := Option.some.inj (sourceP753L17S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0753Block0000.rowP753L17S6O0 p w inside
  · subst k
    have same : P753L17S7O0.box = b := Option.some.inj (sourceP753L17S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0753Block0000.rowP753L17S7O0 p w inside
  · subst k
    have same : P753L17S8O0.box = b := Option.some.inj (sourceP753L17S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0753Block0000.rowP753L17S8O0 p w inside
  · subst k
    have same : P753L17S9O0.box = b := Option.some.inj (sourceP753L17S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0753Block0000.rowP753L17S9O0 p w inside
  · subst k
    have same : P753L17S10O0.box = b := Option.some.inj (sourceP753L17S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0753Block0000.rowP753L17S10O0 p w inside
  · subst k
    have same : P753L17S11O0.box = b := Option.some.inj (sourceP753L17S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0753Block0000.rowP753L17S11O0 p w inside
  · subst k
    have same : P753L17S12O0.box = b := Option.some.inj (sourceP753L17S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0753Block0000.rowP753L17S12O0 p w inside
  · subst k
    have same : P753L17S13O0.box = b := Option.some.inj (sourceP753L17S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0753Block0000.rowP753L17S13O0 p w inside
  · subst k
    have same : P753L190S7O0.box = b := Option.some.inj (sourceP753L190S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0753Block0000.rowP753L190S7O0 p w inside
  · subst k
    have same : P753L190S10O0.box = b := Option.some.inj (sourceP753L190S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0753Block0000.rowP753L190S10O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0753Block0000
