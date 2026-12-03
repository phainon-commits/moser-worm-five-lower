import Cloud.Route.Crop.AppliedLinksPart0527Block0003
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0527Block0003
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((527,405,0,0),P527L405S0O0.box),((527,405,1,0),P527L405S1O0.box),((527,423,0,0),P527L423S0O0.box),((527,423,1,0),P527L423S1O0.box),((527,423,2,0),P527L423S2O0.box),((527,435,0,0),P527L435S0O0.box),((527,435,1,0),P527L435S1O0.box),((527,435,4,0),P527L435S4O0.box),((527,435,5,0),P527L435S5O0.box),((527,435,6,0),P527L435S6O0.box),((527,435,7,0),P527L435S7O0.box),((527,435,8,0),P527L435S8O0.box),((527,435,12,0),P527L435S12O0.box),((527,435,13,0),P527L435S13O0.box),((527,435,14,0),P527L435S14O0.box),((527,441,5,0),P527L441S5O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP527L405S0O0 : source (527,405,0,0) = some P527L405S0O0.box := by decide +kernel
theorem sourceP527L405S1O0 : source (527,405,1,0) = some P527L405S1O0.box := by decide +kernel
theorem sourceP527L423S0O0 : source (527,423,0,0) = some P527L423S0O0.box := by decide +kernel
theorem sourceP527L423S1O0 : source (527,423,1,0) = some P527L423S1O0.box := by decide +kernel
theorem sourceP527L423S2O0 : source (527,423,2,0) = some P527L423S2O0.box := by decide +kernel
theorem sourceP527L435S0O0 : source (527,435,0,0) = some P527L435S0O0.box := by decide +kernel
theorem sourceP527L435S1O0 : source (527,435,1,0) = some P527L435S1O0.box := by decide +kernel
theorem sourceP527L435S4O0 : source (527,435,4,0) = some P527L435S4O0.box := by decide +kernel
theorem sourceP527L435S5O0 : source (527,435,5,0) = some P527L435S5O0.box := by decide +kernel
theorem sourceP527L435S6O0 : source (527,435,6,0) = some P527L435S6O0.box := by decide +kernel
theorem sourceP527L435S7O0 : source (527,435,7,0) = some P527L435S7O0.box := by decide +kernel
theorem sourceP527L435S8O0 : source (527,435,8,0) = some P527L435S8O0.box := by decide +kernel
theorem sourceP527L435S12O0 : source (527,435,12,0) = some P527L435S12O0.box := by decide +kernel
theorem sourceP527L435S13O0 : source (527,435,13,0) = some P527L435S13O0.box := by decide +kernel
theorem sourceP527L435S14O0 : source (527,435,14,0) = some P527L435S14O0.box := by decide +kernel
theorem sourceP527L441S5O0 : source (527,441,5,0) = some P527L441S5O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (527,405,0,0) ∨ k = (527,405,1,0) ∨ k = (527,423,0,0) ∨ k = (527,423,1,0) ∨ k = (527,423,2,0) ∨ k = (527,435,0,0) ∨ k = (527,435,1,0) ∨ k = (527,435,4,0) ∨ k = (527,435,5,0) ∨ k = (527,435,6,0) ∨ k = (527,435,7,0) ∨ k = (527,435,8,0) ∨ k = (527,435,12,0) ∨ k = (527,435,13,0) ∨ k = (527,435,14,0) ∨ k = (527,441,5,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0527.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P527L405S0O0.box = b := Option.some.inj (sourceP527L405S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0003.rowP527L405S0O0 p w inside
  · subst k
    have same : P527L405S1O0.box = b := Option.some.inj (sourceP527L405S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0003.rowP527L405S1O0 p w inside
  · subst k
    have same : P527L423S0O0.box = b := Option.some.inj (sourceP527L423S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0003.rowP527L423S0O0 p w inside
  · subst k
    have same : P527L423S1O0.box = b := Option.some.inj (sourceP527L423S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0003.rowP527L423S1O0 p w inside
  · subst k
    have same : P527L423S2O0.box = b := Option.some.inj (sourceP527L423S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0003.rowP527L423S2O0 p w inside
  · subst k
    have same : P527L435S0O0.box = b := Option.some.inj (sourceP527L435S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0003.rowP527L435S0O0 p w inside
  · subst k
    have same : P527L435S1O0.box = b := Option.some.inj (sourceP527L435S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0003.rowP527L435S1O0 p w inside
  · subst k
    have same : P527L435S4O0.box = b := Option.some.inj (sourceP527L435S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0003.rowP527L435S4O0 p w inside
  · subst k
    have same : P527L435S5O0.box = b := Option.some.inj (sourceP527L435S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0003.rowP527L435S5O0 p w inside
  · subst k
    have same : P527L435S6O0.box = b := Option.some.inj (sourceP527L435S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0003.rowP527L435S6O0 p w inside
  · subst k
    have same : P527L435S7O0.box = b := Option.some.inj (sourceP527L435S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0003.rowP527L435S7O0 p w inside
  · subst k
    have same : P527L435S8O0.box = b := Option.some.inj (sourceP527L435S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0003.rowP527L435S8O0 p w inside
  · subst k
    have same : P527L435S12O0.box = b := Option.some.inj (sourceP527L435S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0003.rowP527L435S12O0 p w inside
  · subst k
    have same : P527L435S13O0.box = b := Option.some.inj (sourceP527L435S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0003.rowP527L435S13O0 p w inside
  · subst k
    have same : P527L435S14O0.box = b := Option.some.inj (sourceP527L435S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0003.rowP527L435S14O0 p w inside
  · subst k
    have same : P527L441S5O0.box = b := Option.some.inj (sourceP527L441S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0003.rowP527L441S5O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0527Block0003
