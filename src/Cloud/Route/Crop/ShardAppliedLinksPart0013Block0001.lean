import Cloud.Route.Crop.AppliedLinksPart0013Block0001
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0013Block0001
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((13,786,7,0),P13L786S7O0.box),((13,786,9,0),P13L786S9O0.box),((13,786,11,0),P13L786S11O0.box),((13,786,12,0),P13L786S12O0.box),((13,786,13,0),P13L786S13O0.box),((13,786,14,0),P13L786S14O0.box),((13,786,15,0),P13L786S15O0.box),((13,799,0,0),P13L799S0O0.box),((13,799,1,0),P13L799S1O0.box),((13,799,2,0),P13L799S2O0.box),((13,799,3,0),P13L799S3O0.box),((13,799,4,0),P13L799S4O0.box),((13,799,5,0),P13L799S5O0.box),((13,799,9,0),P13L799S9O0.box),((13,799,10,0),P13L799S10O0.box),((13,799,11,0),P13L799S11O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP13L786S7O0 : source (13,786,7,0) = some P13L786S7O0.box := by decide +kernel
theorem sourceP13L786S9O0 : source (13,786,9,0) = some P13L786S9O0.box := by decide +kernel
theorem sourceP13L786S11O0 : source (13,786,11,0) = some P13L786S11O0.box := by decide +kernel
theorem sourceP13L786S12O0 : source (13,786,12,0) = some P13L786S12O0.box := by decide +kernel
theorem sourceP13L786S13O0 : source (13,786,13,0) = some P13L786S13O0.box := by decide +kernel
theorem sourceP13L786S14O0 : source (13,786,14,0) = some P13L786S14O0.box := by decide +kernel
theorem sourceP13L786S15O0 : source (13,786,15,0) = some P13L786S15O0.box := by decide +kernel
theorem sourceP13L799S0O0 : source (13,799,0,0) = some P13L799S0O0.box := by decide +kernel
theorem sourceP13L799S1O0 : source (13,799,1,0) = some P13L799S1O0.box := by decide +kernel
theorem sourceP13L799S2O0 : source (13,799,2,0) = some P13L799S2O0.box := by decide +kernel
theorem sourceP13L799S3O0 : source (13,799,3,0) = some P13L799S3O0.box := by decide +kernel
theorem sourceP13L799S4O0 : source (13,799,4,0) = some P13L799S4O0.box := by decide +kernel
theorem sourceP13L799S5O0 : source (13,799,5,0) = some P13L799S5O0.box := by decide +kernel
theorem sourceP13L799S9O0 : source (13,799,9,0) = some P13L799S9O0.box := by decide +kernel
theorem sourceP13L799S10O0 : source (13,799,10,0) = some P13L799S10O0.box := by decide +kernel
theorem sourceP13L799S11O0 : source (13,799,11,0) = some P13L799S11O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (13,786,7,0) ∨ k = (13,786,9,0) ∨ k = (13,786,11,0) ∨ k = (13,786,12,0) ∨ k = (13,786,13,0) ∨ k = (13,786,14,0) ∨ k = (13,786,15,0) ∨ k = (13,799,0,0) ∨ k = (13,799,1,0) ∨ k = (13,799,2,0) ∨ k = (13,799,3,0) ∨ k = (13,799,4,0) ∨ k = (13,799,5,0) ∨ k = (13,799,9,0) ∨ k = (13,799,10,0) ∨ k = (13,799,11,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0013.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P13L786S7O0.box = b := Option.some.inj (sourceP13L786S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0013Block0001.rowP13L786S7O0 p w inside
  · subst k
    have same : P13L786S9O0.box = b := Option.some.inj (sourceP13L786S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0013Block0001.rowP13L786S9O0 p w inside
  · subst k
    have same : P13L786S11O0.box = b := Option.some.inj (sourceP13L786S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0013Block0001.rowP13L786S11O0 p w inside
  · subst k
    have same : P13L786S12O0.box = b := Option.some.inj (sourceP13L786S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0013Block0001.rowP13L786S12O0 p w inside
  · subst k
    have same : P13L786S13O0.box = b := Option.some.inj (sourceP13L786S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0013Block0001.rowP13L786S13O0 p w inside
  · subst k
    have same : P13L786S14O0.box = b := Option.some.inj (sourceP13L786S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0013Block0001.rowP13L786S14O0 p w inside
  · subst k
    have same : P13L786S15O0.box = b := Option.some.inj (sourceP13L786S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0013Block0001.rowP13L786S15O0 p w inside
  · subst k
    have same : P13L799S0O0.box = b := Option.some.inj (sourceP13L799S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0013Block0001.rowP13L799S0O0 p w inside
  · subst k
    have same : P13L799S1O0.box = b := Option.some.inj (sourceP13L799S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0013Block0001.rowP13L799S1O0 p w inside
  · subst k
    have same : P13L799S2O0.box = b := Option.some.inj (sourceP13L799S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0013Block0001.rowP13L799S2O0 p w inside
  · subst k
    have same : P13L799S3O0.box = b := Option.some.inj (sourceP13L799S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0013Block0001.rowP13L799S3O0 p w inside
  · subst k
    have same : P13L799S4O0.box = b := Option.some.inj (sourceP13L799S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0013Block0001.rowP13L799S4O0 p w inside
  · subst k
    have same : P13L799S5O0.box = b := Option.some.inj (sourceP13L799S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0013Block0001.rowP13L799S5O0 p w inside
  · subst k
    have same : P13L799S9O0.box = b := Option.some.inj (sourceP13L799S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0013Block0001.rowP13L799S9O0 p w inside
  · subst k
    have same : P13L799S10O0.box = b := Option.some.inj (sourceP13L799S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0013Block0001.rowP13L799S10O0 p w inside
  · subst k
    have same : P13L799S11O0.box = b := Option.some.inj (sourceP13L799S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0013Block0001.rowP13L799S11O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0013Block0001
