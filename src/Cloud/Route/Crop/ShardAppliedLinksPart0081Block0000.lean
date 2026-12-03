import Cloud.Route.Crop.AppliedLinksPart0081Block0000
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0081Block0000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((81,27,0,0),P81L27S0O0.box),((81,27,4,0),P81L27S4O0.box),((81,27,5,0),P81L27S5O0.box),((81,29,0,0),P81L29S0O0.box),((81,29,4,0),P81L29S4O0.box),((81,29,5,0),P81L29S5O0.box),((81,29,6,0),P81L29S6O0.box),((81,29,7,0),P81L29S7O0.box),((81,31,0,0),P81L31S0O0.box),((81,31,1,0),P81L31S1O0.box),((81,31,2,0),P81L31S2O0.box),((81,31,3,0),P81L31S3O0.box),((81,31,4,0),P81L31S4O0.box),((81,31,5,0),P81L31S5O0.box),((81,31,6,0),P81L31S6O0.box),((81,31,7,0),P81L31S7O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP81L27S0O0 : source (81,27,0,0) = some P81L27S0O0.box := by decide +kernel
theorem sourceP81L27S4O0 : source (81,27,4,0) = some P81L27S4O0.box := by decide +kernel
theorem sourceP81L27S5O0 : source (81,27,5,0) = some P81L27S5O0.box := by decide +kernel
theorem sourceP81L29S0O0 : source (81,29,0,0) = some P81L29S0O0.box := by decide +kernel
theorem sourceP81L29S4O0 : source (81,29,4,0) = some P81L29S4O0.box := by decide +kernel
theorem sourceP81L29S5O0 : source (81,29,5,0) = some P81L29S5O0.box := by decide +kernel
theorem sourceP81L29S6O0 : source (81,29,6,0) = some P81L29S6O0.box := by decide +kernel
theorem sourceP81L29S7O0 : source (81,29,7,0) = some P81L29S7O0.box := by decide +kernel
theorem sourceP81L31S0O0 : source (81,31,0,0) = some P81L31S0O0.box := by decide +kernel
theorem sourceP81L31S1O0 : source (81,31,1,0) = some P81L31S1O0.box := by decide +kernel
theorem sourceP81L31S2O0 : source (81,31,2,0) = some P81L31S2O0.box := by decide +kernel
theorem sourceP81L31S3O0 : source (81,31,3,0) = some P81L31S3O0.box := by decide +kernel
theorem sourceP81L31S4O0 : source (81,31,4,0) = some P81L31S4O0.box := by decide +kernel
theorem sourceP81L31S5O0 : source (81,31,5,0) = some P81L31S5O0.box := by decide +kernel
theorem sourceP81L31S6O0 : source (81,31,6,0) = some P81L31S6O0.box := by decide +kernel
theorem sourceP81L31S7O0 : source (81,31,7,0) = some P81L31S7O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (81,27,0,0) ∨ k = (81,27,4,0) ∨ k = (81,27,5,0) ∨ k = (81,29,0,0) ∨ k = (81,29,4,0) ∨ k = (81,29,5,0) ∨ k = (81,29,6,0) ∨ k = (81,29,7,0) ∨ k = (81,31,0,0) ∨ k = (81,31,1,0) ∨ k = (81,31,2,0) ∨ k = (81,31,3,0) ∨ k = (81,31,4,0) ∨ k = (81,31,5,0) ∨ k = (81,31,6,0) ∨ k = (81,31,7,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0081.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P81L27S0O0.box = b := Option.some.inj (sourceP81L27S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0081Block0000.rowP81L27S0O0 p w inside
  · subst k
    have same : P81L27S4O0.box = b := Option.some.inj (sourceP81L27S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0081Block0000.rowP81L27S4O0 p w inside
  · subst k
    have same : P81L27S5O0.box = b := Option.some.inj (sourceP81L27S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0081Block0000.rowP81L27S5O0 p w inside
  · subst k
    have same : P81L29S0O0.box = b := Option.some.inj (sourceP81L29S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0081Block0000.rowP81L29S0O0 p w inside
  · subst k
    have same : P81L29S4O0.box = b := Option.some.inj (sourceP81L29S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0081Block0000.rowP81L29S4O0 p w inside
  · subst k
    have same : P81L29S5O0.box = b := Option.some.inj (sourceP81L29S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0081Block0000.rowP81L29S5O0 p w inside
  · subst k
    have same : P81L29S6O0.box = b := Option.some.inj (sourceP81L29S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0081Block0000.rowP81L29S6O0 p w inside
  · subst k
    have same : P81L29S7O0.box = b := Option.some.inj (sourceP81L29S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0081Block0000.rowP81L29S7O0 p w inside
  · subst k
    have same : P81L31S0O0.box = b := Option.some.inj (sourceP81L31S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0081Block0000.rowP81L31S0O0 p w inside
  · subst k
    have same : P81L31S1O0.box = b := Option.some.inj (sourceP81L31S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0081Block0000.rowP81L31S1O0 p w inside
  · subst k
    have same : P81L31S2O0.box = b := Option.some.inj (sourceP81L31S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0081Block0000.rowP81L31S2O0 p w inside
  · subst k
    have same : P81L31S3O0.box = b := Option.some.inj (sourceP81L31S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0081Block0000.rowP81L31S3O0 p w inside
  · subst k
    have same : P81L31S4O0.box = b := Option.some.inj (sourceP81L31S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0081Block0000.rowP81L31S4O0 p w inside
  · subst k
    have same : P81L31S5O0.box = b := Option.some.inj (sourceP81L31S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0081Block0000.rowP81L31S5O0 p w inside
  · subst k
    have same : P81L31S6O0.box = b := Option.some.inj (sourceP81L31S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0081Block0000.rowP81L31S6O0 p w inside
  · subst k
    have same : P81L31S7O0.box = b := Option.some.inj (sourceP81L31S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0081Block0000.rowP81L31S7O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0081Block0000
