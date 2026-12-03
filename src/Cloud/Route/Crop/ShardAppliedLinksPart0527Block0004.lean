import Cloud.Route.Crop.AppliedLinksPart0527Block0004
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0527Block0004
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((527,442,6,0),P527L442S6O0.box),((527,462,0,0),P527L462S0O0.box),((527,462,1,0),P527L462S1O0.box),((527,477,0,0),P527L477S0O0.box),((527,482,0,0),P527L482S0O0.box),((527,497,0,0),P527L497S0O0.box),((527,497,1,0),P527L497S1O0.box),((527,530,8,0),P527L530S8O0.box),((527,549,0,0),P527L549S0O0.box),((527,549,1,0),P527L549S1O0.box),((527,549,2,0),P527L549S2O0.box),((527,549,3,0),P527L549S3O0.box),((527,549,4,0),P527L549S4O0.box),((527,549,5,0),P527L549S5O0.box),((527,549,7,0),P527L549S7O0.box),((527,555,0,0),P527L555S0O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP527L442S6O0 : source (527,442,6,0) = some P527L442S6O0.box := by decide +kernel
theorem sourceP527L462S0O0 : source (527,462,0,0) = some P527L462S0O0.box := by decide +kernel
theorem sourceP527L462S1O0 : source (527,462,1,0) = some P527L462S1O0.box := by decide +kernel
theorem sourceP527L477S0O0 : source (527,477,0,0) = some P527L477S0O0.box := by decide +kernel
theorem sourceP527L482S0O0 : source (527,482,0,0) = some P527L482S0O0.box := by decide +kernel
theorem sourceP527L497S0O0 : source (527,497,0,0) = some P527L497S0O0.box := by decide +kernel
theorem sourceP527L497S1O0 : source (527,497,1,0) = some P527L497S1O0.box := by decide +kernel
theorem sourceP527L530S8O0 : source (527,530,8,0) = some P527L530S8O0.box := by decide +kernel
theorem sourceP527L549S0O0 : source (527,549,0,0) = some P527L549S0O0.box := by decide +kernel
theorem sourceP527L549S1O0 : source (527,549,1,0) = some P527L549S1O0.box := by decide +kernel
theorem sourceP527L549S2O0 : source (527,549,2,0) = some P527L549S2O0.box := by decide +kernel
theorem sourceP527L549S3O0 : source (527,549,3,0) = some P527L549S3O0.box := by decide +kernel
theorem sourceP527L549S4O0 : source (527,549,4,0) = some P527L549S4O0.box := by decide +kernel
theorem sourceP527L549S5O0 : source (527,549,5,0) = some P527L549S5O0.box := by decide +kernel
theorem sourceP527L549S7O0 : source (527,549,7,0) = some P527L549S7O0.box := by decide +kernel
theorem sourceP527L555S0O0 : source (527,555,0,0) = some P527L555S0O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (527,442,6,0) ∨ k = (527,462,0,0) ∨ k = (527,462,1,0) ∨ k = (527,477,0,0) ∨ k = (527,482,0,0) ∨ k = (527,497,0,0) ∨ k = (527,497,1,0) ∨ k = (527,530,8,0) ∨ k = (527,549,0,0) ∨ k = (527,549,1,0) ∨ k = (527,549,2,0) ∨ k = (527,549,3,0) ∨ k = (527,549,4,0) ∨ k = (527,549,5,0) ∨ k = (527,549,7,0) ∨ k = (527,555,0,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0527.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P527L442S6O0.box = b := Option.some.inj (sourceP527L442S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0004.rowP527L442S6O0 p w inside
  · subst k
    have same : P527L462S0O0.box = b := Option.some.inj (sourceP527L462S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0004.rowP527L462S0O0 p w inside
  · subst k
    have same : P527L462S1O0.box = b := Option.some.inj (sourceP527L462S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0004.rowP527L462S1O0 p w inside
  · subst k
    have same : P527L477S0O0.box = b := Option.some.inj (sourceP527L477S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0004.rowP527L477S0O0 p w inside
  · subst k
    have same : P527L482S0O0.box = b := Option.some.inj (sourceP527L482S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0004.rowP527L482S0O0 p w inside
  · subst k
    have same : P527L497S0O0.box = b := Option.some.inj (sourceP527L497S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0004.rowP527L497S0O0 p w inside
  · subst k
    have same : P527L497S1O0.box = b := Option.some.inj (sourceP527L497S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0004.rowP527L497S1O0 p w inside
  · subst k
    have same : P527L530S8O0.box = b := Option.some.inj (sourceP527L530S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0004.rowP527L530S8O0 p w inside
  · subst k
    have same : P527L549S0O0.box = b := Option.some.inj (sourceP527L549S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0004.rowP527L549S0O0 p w inside
  · subst k
    have same : P527L549S1O0.box = b := Option.some.inj (sourceP527L549S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0004.rowP527L549S1O0 p w inside
  · subst k
    have same : P527L549S2O0.box = b := Option.some.inj (sourceP527L549S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0004.rowP527L549S2O0 p w inside
  · subst k
    have same : P527L549S3O0.box = b := Option.some.inj (sourceP527L549S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0004.rowP527L549S3O0 p w inside
  · subst k
    have same : P527L549S4O0.box = b := Option.some.inj (sourceP527L549S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0004.rowP527L549S4O0 p w inside
  · subst k
    have same : P527L549S5O0.box = b := Option.some.inj (sourceP527L549S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0004.rowP527L549S5O0 p w inside
  · subst k
    have same : P527L549S7O0.box = b := Option.some.inj (sourceP527L549S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0004.rowP527L549S7O0 p w inside
  · subst k
    have same : P527L555S0O0.box = b := Option.some.inj (sourceP527L555S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0004.rowP527L555S0O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0527Block0004
