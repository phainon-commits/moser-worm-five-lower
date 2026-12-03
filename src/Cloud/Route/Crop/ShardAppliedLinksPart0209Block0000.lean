import Cloud.Route.Crop.AppliedLinksPart0209Block0000
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0209Block0000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((209,55,0,0),P209L55S0O0.box),((209,55,1,0),P209L55S1O0.box),((209,55,2,0),P209L55S2O0.box),((209,55,3,0),P209L55S3O0.box),((209,607,0,0),P209L607S0O0.box),((209,607,1,0),P209L607S1O0.box),((209,607,2,0),P209L607S2O0.box),((209,607,3,0),P209L607S3O0.box),((209,607,4,0),P209L607S4O0.box),((209,607,5,0),P209L607S5O0.box),((209,607,6,0),P209L607S6O0.box),((209,607,7,0),P209L607S7O0.box),((209,607,8,0),P209L607S8O0.box),((209,607,9,0),P209L607S9O0.box),((209,1106,0,0),P209L1106S0O0.box),((209,1106,1,0),P209L1106S1O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP209L55S0O0 : source (209,55,0,0) = some P209L55S0O0.box := by decide +kernel
theorem sourceP209L55S1O0 : source (209,55,1,0) = some P209L55S1O0.box := by decide +kernel
theorem sourceP209L55S2O0 : source (209,55,2,0) = some P209L55S2O0.box := by decide +kernel
theorem sourceP209L55S3O0 : source (209,55,3,0) = some P209L55S3O0.box := by decide +kernel
theorem sourceP209L607S0O0 : source (209,607,0,0) = some P209L607S0O0.box := by decide +kernel
theorem sourceP209L607S1O0 : source (209,607,1,0) = some P209L607S1O0.box := by decide +kernel
theorem sourceP209L607S2O0 : source (209,607,2,0) = some P209L607S2O0.box := by decide +kernel
theorem sourceP209L607S3O0 : source (209,607,3,0) = some P209L607S3O0.box := by decide +kernel
theorem sourceP209L607S4O0 : source (209,607,4,0) = some P209L607S4O0.box := by decide +kernel
theorem sourceP209L607S5O0 : source (209,607,5,0) = some P209L607S5O0.box := by decide +kernel
theorem sourceP209L607S6O0 : source (209,607,6,0) = some P209L607S6O0.box := by decide +kernel
theorem sourceP209L607S7O0 : source (209,607,7,0) = some P209L607S7O0.box := by decide +kernel
theorem sourceP209L607S8O0 : source (209,607,8,0) = some P209L607S8O0.box := by decide +kernel
theorem sourceP209L607S9O0 : source (209,607,9,0) = some P209L607S9O0.box := by decide +kernel
theorem sourceP209L1106S0O0 : source (209,1106,0,0) = some P209L1106S0O0.box := by decide +kernel
theorem sourceP209L1106S1O0 : source (209,1106,1,0) = some P209L1106S1O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (209,55,0,0) ∨ k = (209,55,1,0) ∨ k = (209,55,2,0) ∨ k = (209,55,3,0) ∨ k = (209,607,0,0) ∨ k = (209,607,1,0) ∨ k = (209,607,2,0) ∨ k = (209,607,3,0) ∨ k = (209,607,4,0) ∨ k = (209,607,5,0) ∨ k = (209,607,6,0) ∨ k = (209,607,7,0) ∨ k = (209,607,8,0) ∨ k = (209,607,9,0) ∨ k = (209,1106,0,0) ∨ k = (209,1106,1,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0209.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P209L55S0O0.box = b := Option.some.inj (sourceP209L55S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0209Block0000.rowP209L55S0O0 p w inside
  · subst k
    have same : P209L55S1O0.box = b := Option.some.inj (sourceP209L55S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0209Block0000.rowP209L55S1O0 p w inside
  · subst k
    have same : P209L55S2O0.box = b := Option.some.inj (sourceP209L55S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0209Block0000.rowP209L55S2O0 p w inside
  · subst k
    have same : P209L55S3O0.box = b := Option.some.inj (sourceP209L55S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0209Block0000.rowP209L55S3O0 p w inside
  · subst k
    have same : P209L607S0O0.box = b := Option.some.inj (sourceP209L607S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0209Block0000.rowP209L607S0O0 p w inside
  · subst k
    have same : P209L607S1O0.box = b := Option.some.inj (sourceP209L607S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0209Block0000.rowP209L607S1O0 p w inside
  · subst k
    have same : P209L607S2O0.box = b := Option.some.inj (sourceP209L607S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0209Block0000.rowP209L607S2O0 p w inside
  · subst k
    have same : P209L607S3O0.box = b := Option.some.inj (sourceP209L607S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0209Block0000.rowP209L607S3O0 p w inside
  · subst k
    have same : P209L607S4O0.box = b := Option.some.inj (sourceP209L607S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0209Block0000.rowP209L607S4O0 p w inside
  · subst k
    have same : P209L607S5O0.box = b := Option.some.inj (sourceP209L607S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0209Block0000.rowP209L607S5O0 p w inside
  · subst k
    have same : P209L607S6O0.box = b := Option.some.inj (sourceP209L607S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0209Block0000.rowP209L607S6O0 p w inside
  · subst k
    have same : P209L607S7O0.box = b := Option.some.inj (sourceP209L607S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0209Block0000.rowP209L607S7O0 p w inside
  · subst k
    have same : P209L607S8O0.box = b := Option.some.inj (sourceP209L607S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0209Block0000.rowP209L607S8O0 p w inside
  · subst k
    have same : P209L607S9O0.box = b := Option.some.inj (sourceP209L607S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0209Block0000.rowP209L607S9O0 p w inside
  · subst k
    have same : P209L1106S0O0.box = b := Option.some.inj (sourceP209L1106S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0209Block0000.rowP209L1106S0O0 p w inside
  · subst k
    have same : P209L1106S1O0.box = b := Option.some.inj (sourceP209L1106S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0209Block0000.rowP209L1106S1O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0209Block0000
