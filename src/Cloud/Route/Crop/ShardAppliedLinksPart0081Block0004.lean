import Cloud.Route.Crop.AppliedLinksPart0081Block0004
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0081Block0004
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((81,86,6,0),P81L86S6O0.box),((81,86,7,0),P81L86S7O0.box),((81,87,0,0),P81L87S0O0.box),((81,87,1,0),P81L87S1O0.box),((81,87,2,0),P81L87S2O0.box),((81,87,3,0),P81L87S3O0.box),((81,98,0,0),P81L98S0O0.box),((81,121,0,0),P81L121S0O0.box),((81,225,0,0),P81L225S0O0.box),((81,225,9,0),P81L225S9O0.box),((81,245,2,0),P81L245S2O0.box),((81,245,4,0),P81L245S4O0.box),((81,245,5,0),P81L245S5O0.box),((81,245,7,0),P81L245S7O0.box),((81,249,2,0),P81L249S2O0.box),((81,249,3,0),P81L249S3O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP81L86S6O0 : source (81,86,6,0) = some P81L86S6O0.box := by decide +kernel
theorem sourceP81L86S7O0 : source (81,86,7,0) = some P81L86S7O0.box := by decide +kernel
theorem sourceP81L87S0O0 : source (81,87,0,0) = some P81L87S0O0.box := by decide +kernel
theorem sourceP81L87S1O0 : source (81,87,1,0) = some P81L87S1O0.box := by decide +kernel
theorem sourceP81L87S2O0 : source (81,87,2,0) = some P81L87S2O0.box := by decide +kernel
theorem sourceP81L87S3O0 : source (81,87,3,0) = some P81L87S3O0.box := by decide +kernel
theorem sourceP81L98S0O0 : source (81,98,0,0) = some P81L98S0O0.box := by decide +kernel
theorem sourceP81L121S0O0 : source (81,121,0,0) = some P81L121S0O0.box := by decide +kernel
theorem sourceP81L225S0O0 : source (81,225,0,0) = some P81L225S0O0.box := by decide +kernel
theorem sourceP81L225S9O0 : source (81,225,9,0) = some P81L225S9O0.box := by decide +kernel
theorem sourceP81L245S2O0 : source (81,245,2,0) = some P81L245S2O0.box := by decide +kernel
theorem sourceP81L245S4O0 : source (81,245,4,0) = some P81L245S4O0.box := by decide +kernel
theorem sourceP81L245S5O0 : source (81,245,5,0) = some P81L245S5O0.box := by decide +kernel
theorem sourceP81L245S7O0 : source (81,245,7,0) = some P81L245S7O0.box := by decide +kernel
theorem sourceP81L249S2O0 : source (81,249,2,0) = some P81L249S2O0.box := by decide +kernel
theorem sourceP81L249S3O0 : source (81,249,3,0) = some P81L249S3O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (81,86,6,0) ∨ k = (81,86,7,0) ∨ k = (81,87,0,0) ∨ k = (81,87,1,0) ∨ k = (81,87,2,0) ∨ k = (81,87,3,0) ∨ k = (81,98,0,0) ∨ k = (81,121,0,0) ∨ k = (81,225,0,0) ∨ k = (81,225,9,0) ∨ k = (81,245,2,0) ∨ k = (81,245,4,0) ∨ k = (81,245,5,0) ∨ k = (81,245,7,0) ∨ k = (81,249,2,0) ∨ k = (81,249,3,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0081.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P81L86S6O0.box = b := Option.some.inj (sourceP81L86S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0081Block0004.rowP81L86S6O0 p w inside
  · subst k
    have same : P81L86S7O0.box = b := Option.some.inj (sourceP81L86S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0081Block0004.rowP81L86S7O0 p w inside
  · subst k
    have same : P81L87S0O0.box = b := Option.some.inj (sourceP81L87S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0081Block0004.rowP81L87S0O0 p w inside
  · subst k
    have same : P81L87S1O0.box = b := Option.some.inj (sourceP81L87S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0081Block0004.rowP81L87S1O0 p w inside
  · subst k
    have same : P81L87S2O0.box = b := Option.some.inj (sourceP81L87S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0081Block0004.rowP81L87S2O0 p w inside
  · subst k
    have same : P81L87S3O0.box = b := Option.some.inj (sourceP81L87S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0081Block0004.rowP81L87S3O0 p w inside
  · subst k
    have same : P81L98S0O0.box = b := Option.some.inj (sourceP81L98S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0081Block0004.rowP81L98S0O0 p w inside
  · subst k
    have same : P81L121S0O0.box = b := Option.some.inj (sourceP81L121S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0081Block0004.rowP81L121S0O0 p w inside
  · subst k
    have same : P81L225S0O0.box = b := Option.some.inj (sourceP81L225S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0081Block0004.rowP81L225S0O0 p w inside
  · subst k
    have same : P81L225S9O0.box = b := Option.some.inj (sourceP81L225S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0081Block0004.rowP81L225S9O0 p w inside
  · subst k
    have same : P81L245S2O0.box = b := Option.some.inj (sourceP81L245S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0081Block0004.rowP81L245S2O0 p w inside
  · subst k
    have same : P81L245S4O0.box = b := Option.some.inj (sourceP81L245S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0081Block0004.rowP81L245S4O0 p w inside
  · subst k
    have same : P81L245S5O0.box = b := Option.some.inj (sourceP81L245S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0081Block0004.rowP81L245S5O0 p w inside
  · subst k
    have same : P81L245S7O0.box = b := Option.some.inj (sourceP81L245S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0081Block0004.rowP81L245S7O0 p w inside
  · subst k
    have same : P81L249S2O0.box = b := Option.some.inj (sourceP81L249S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0081Block0004.rowP81L249S2O0 p w inside
  · subst k
    have same : P81L249S3O0.box = b := Option.some.inj (sourceP81L249S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0081Block0004.rowP81L249S3O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0081Block0004
