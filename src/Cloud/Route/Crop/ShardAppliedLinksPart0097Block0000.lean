import Cloud.Route.Crop.AppliedLinksPart0097Block0000
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0097Block0000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((97,105,0,0),P97L105S0O0.box),((97,105,1,0),P97L105S1O0.box),((97,105,2,0),P97L105S2O0.box),((97,105,5,0),P97L105S5O0.box),((97,112,0,0),P97L112S0O0.box),((97,112,1,0),P97L112S1O0.box),((97,112,2,0),P97L112S2O0.box),((97,112,3,0),P97L112S3O0.box),((97,112,5,0),P97L112S5O0.box),((97,112,7,0),P97L112S7O0.box),((97,112,9,0),P97L112S9O0.box),((97,155,0,0),P97L155S0O0.box),((97,155,1,0),P97L155S1O0.box),((97,155,2,0),P97L155S2O0.box),((97,155,7,0),P97L155S7O0.box),((97,174,0,0),P97L174S0O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP97L105S0O0 : source (97,105,0,0) = some P97L105S0O0.box := by decide +kernel
theorem sourceP97L105S1O0 : source (97,105,1,0) = some P97L105S1O0.box := by decide +kernel
theorem sourceP97L105S2O0 : source (97,105,2,0) = some P97L105S2O0.box := by decide +kernel
theorem sourceP97L105S5O0 : source (97,105,5,0) = some P97L105S5O0.box := by decide +kernel
theorem sourceP97L112S0O0 : source (97,112,0,0) = some P97L112S0O0.box := by decide +kernel
theorem sourceP97L112S1O0 : source (97,112,1,0) = some P97L112S1O0.box := by decide +kernel
theorem sourceP97L112S2O0 : source (97,112,2,0) = some P97L112S2O0.box := by decide +kernel
theorem sourceP97L112S3O0 : source (97,112,3,0) = some P97L112S3O0.box := by decide +kernel
theorem sourceP97L112S5O0 : source (97,112,5,0) = some P97L112S5O0.box := by decide +kernel
theorem sourceP97L112S7O0 : source (97,112,7,0) = some P97L112S7O0.box := by decide +kernel
theorem sourceP97L112S9O0 : source (97,112,9,0) = some P97L112S9O0.box := by decide +kernel
theorem sourceP97L155S0O0 : source (97,155,0,0) = some P97L155S0O0.box := by decide +kernel
theorem sourceP97L155S1O0 : source (97,155,1,0) = some P97L155S1O0.box := by decide +kernel
theorem sourceP97L155S2O0 : source (97,155,2,0) = some P97L155S2O0.box := by decide +kernel
theorem sourceP97L155S7O0 : source (97,155,7,0) = some P97L155S7O0.box := by decide +kernel
theorem sourceP97L174S0O0 : source (97,174,0,0) = some P97L174S0O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (97,105,0,0) ∨ k = (97,105,1,0) ∨ k = (97,105,2,0) ∨ k = (97,105,5,0) ∨ k = (97,112,0,0) ∨ k = (97,112,1,0) ∨ k = (97,112,2,0) ∨ k = (97,112,3,0) ∨ k = (97,112,5,0) ∨ k = (97,112,7,0) ∨ k = (97,112,9,0) ∨ k = (97,155,0,0) ∨ k = (97,155,1,0) ∨ k = (97,155,2,0) ∨ k = (97,155,7,0) ∨ k = (97,174,0,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0097.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P97L105S0O0.box = b := Option.some.inj (sourceP97L105S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0097Block0000.rowP97L105S0O0 p w inside
  · subst k
    have same : P97L105S1O0.box = b := Option.some.inj (sourceP97L105S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0097Block0000.rowP97L105S1O0 p w inside
  · subst k
    have same : P97L105S2O0.box = b := Option.some.inj (sourceP97L105S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0097Block0000.rowP97L105S2O0 p w inside
  · subst k
    have same : P97L105S5O0.box = b := Option.some.inj (sourceP97L105S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0097Block0000.rowP97L105S5O0 p w inside
  · subst k
    have same : P97L112S0O0.box = b := Option.some.inj (sourceP97L112S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0097Block0000.rowP97L112S0O0 p w inside
  · subst k
    have same : P97L112S1O0.box = b := Option.some.inj (sourceP97L112S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0097Block0000.rowP97L112S1O0 p w inside
  · subst k
    have same : P97L112S2O0.box = b := Option.some.inj (sourceP97L112S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0097Block0000.rowP97L112S2O0 p w inside
  · subst k
    have same : P97L112S3O0.box = b := Option.some.inj (sourceP97L112S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0097Block0000.rowP97L112S3O0 p w inside
  · subst k
    have same : P97L112S5O0.box = b := Option.some.inj (sourceP97L112S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0097Block0000.rowP97L112S5O0 p w inside
  · subst k
    have same : P97L112S7O0.box = b := Option.some.inj (sourceP97L112S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0097Block0000.rowP97L112S7O0 p w inside
  · subst k
    have same : P97L112S9O0.box = b := Option.some.inj (sourceP97L112S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0097Block0000.rowP97L112S9O0 p w inside
  · subst k
    have same : P97L155S0O0.box = b := Option.some.inj (sourceP97L155S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0097Block0000.rowP97L155S0O0 p w inside
  · subst k
    have same : P97L155S1O0.box = b := Option.some.inj (sourceP97L155S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0097Block0000.rowP97L155S1O0 p w inside
  · subst k
    have same : P97L155S2O0.box = b := Option.some.inj (sourceP97L155S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0097Block0000.rowP97L155S2O0 p w inside
  · subst k
    have same : P97L155S7O0.box = b := Option.some.inj (sourceP97L155S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0097Block0000.rowP97L155S7O0 p w inside
  · subst k
    have same : P97L174S0O0.box = b := Option.some.inj (sourceP97L174S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0097Block0000.rowP97L174S0O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0097Block0000
