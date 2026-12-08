import Cloud.Route.Crop.AppliedLinksPart0527Block0039
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0527Block0039
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((527,2713,7,0),P527L2713S7O0.box),((527,2715,0,0),P527L2715S0O0.box),((527,2715,1,0),P527L2715S1O0.box),((527,2715,2,0),P527L2715S2O0.box),((527,2716,0,0),P527L2716S0O0.box),((527,2716,1,0),P527L2716S1O0.box),((527,2716,4,0),P527L2716S4O0.box),((527,2718,0,0),P527L2718S0O0.box),((527,2718,1,0),P527L2718S1O0.box),((527,2718,2,0),P527L2718S2O0.box),((527,2718,3,0),P527L2718S3O0.box),((527,2718,4,0),P527L2718S4O0.box),((527,2718,5,0),P527L2718S5O0.box),((527,2734,0,0),P527L2734S0O0.box),((527,2871,4,0),P527L2871S4O0.box),((527,2871,5,0),P527L2871S5O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP527L2713S7O0 : source (527,2713,7,0) = some P527L2713S7O0.box := by decide +kernel
theorem sourceP527L2715S0O0 : source (527,2715,0,0) = some P527L2715S0O0.box := by decide +kernel
theorem sourceP527L2715S1O0 : source (527,2715,1,0) = some P527L2715S1O0.box := by decide +kernel
theorem sourceP527L2715S2O0 : source (527,2715,2,0) = some P527L2715S2O0.box := by decide +kernel
theorem sourceP527L2716S0O0 : source (527,2716,0,0) = some P527L2716S0O0.box := by decide +kernel
theorem sourceP527L2716S1O0 : source (527,2716,1,0) = some P527L2716S1O0.box := by decide +kernel
theorem sourceP527L2716S4O0 : source (527,2716,4,0) = some P527L2716S4O0.box := by decide +kernel
theorem sourceP527L2718S0O0 : source (527,2718,0,0) = some P527L2718S0O0.box := by decide +kernel
theorem sourceP527L2718S1O0 : source (527,2718,1,0) = some P527L2718S1O0.box := by decide +kernel
theorem sourceP527L2718S2O0 : source (527,2718,2,0) = some P527L2718S2O0.box := by decide +kernel
theorem sourceP527L2718S3O0 : source (527,2718,3,0) = some P527L2718S3O0.box := by decide +kernel
theorem sourceP527L2718S4O0 : source (527,2718,4,0) = some P527L2718S4O0.box := by decide +kernel
theorem sourceP527L2718S5O0 : source (527,2718,5,0) = some P527L2718S5O0.box := by decide +kernel
theorem sourceP527L2734S0O0 : source (527,2734,0,0) = some P527L2734S0O0.box := by decide +kernel
theorem sourceP527L2871S4O0 : source (527,2871,4,0) = some P527L2871S4O0.box := by decide +kernel
theorem sourceP527L2871S5O0 : source (527,2871,5,0) = some P527L2871S5O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (527,2713,7,0) ∨ k = (527,2715,0,0) ∨ k = (527,2715,1,0) ∨ k = (527,2715,2,0) ∨ k = (527,2716,0,0) ∨ k = (527,2716,1,0) ∨ k = (527,2716,4,0) ∨ k = (527,2718,0,0) ∨ k = (527,2718,1,0) ∨ k = (527,2718,2,0) ∨ k = (527,2718,3,0) ∨ k = (527,2718,4,0) ∨ k = (527,2718,5,0) ∨ k = (527,2734,0,0) ∨ k = (527,2871,4,0) ∨ k = (527,2871,5,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0527.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P527L2713S7O0.box = b := Option.some.inj (sourceP527L2713S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0039.rowP527L2713S7O0 p w inside
  · subst k
    have same : P527L2715S0O0.box = b := Option.some.inj (sourceP527L2715S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0039.rowP527L2715S0O0 p w inside
  · subst k
    have same : P527L2715S1O0.box = b := Option.some.inj (sourceP527L2715S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0039.rowP527L2715S1O0 p w inside
  · subst k
    have same : P527L2715S2O0.box = b := Option.some.inj (sourceP527L2715S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0039.rowP527L2715S2O0 p w inside
  · subst k
    have same : P527L2716S0O0.box = b := Option.some.inj (sourceP527L2716S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0039.rowP527L2716S0O0 p w inside
  · subst k
    have same : P527L2716S1O0.box = b := Option.some.inj (sourceP527L2716S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0039.rowP527L2716S1O0 p w inside
  · subst k
    have same : P527L2716S4O0.box = b := Option.some.inj (sourceP527L2716S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0039.rowP527L2716S4O0 p w inside
  · subst k
    have same : P527L2718S0O0.box = b := Option.some.inj (sourceP527L2718S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0039.rowP527L2718S0O0 p w inside
  · subst k
    have same : P527L2718S1O0.box = b := Option.some.inj (sourceP527L2718S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0039.rowP527L2718S1O0 p w inside
  · subst k
    have same : P527L2718S2O0.box = b := Option.some.inj (sourceP527L2718S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0039.rowP527L2718S2O0 p w inside
  · subst k
    have same : P527L2718S3O0.box = b := Option.some.inj (sourceP527L2718S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0039.rowP527L2718S3O0 p w inside
  · subst k
    have same : P527L2718S4O0.box = b := Option.some.inj (sourceP527L2718S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0039.rowP527L2718S4O0 p w inside
  · subst k
    have same : P527L2718S5O0.box = b := Option.some.inj (sourceP527L2718S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0039.rowP527L2718S5O0 p w inside
  · subst k
    have same : P527L2734S0O0.box = b := Option.some.inj (sourceP527L2734S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0039.rowP527L2734S0O0 p w inside
  · subst k
    have same : P527L2871S4O0.box = b := Option.some.inj (sourceP527L2871S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0039.rowP527L2871S4O0 p w inside
  · subst k
    have same : P527L2871S5O0.box = b := Option.some.inj (sourceP527L2871S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0039.rowP527L2871S5O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0527Block0039
