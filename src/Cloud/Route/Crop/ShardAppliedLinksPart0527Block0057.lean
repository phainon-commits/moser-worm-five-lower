import Cloud.Route.Crop.AppliedLinksPart0527Block0057
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0527Block0057
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((527,5013,1,0),P527L5013S1O0.box),((527,5013,2,0),P527L5013S2O0.box),((527,5013,3,0),P527L5013S3O0.box),((527,5013,4,0),P527L5013S4O0.box),((527,5013,5,0),P527L5013S5O0.box),((527,5013,6,0),P527L5013S6O0.box),((527,5013,7,0),P527L5013S7O0.box),((527,5013,8,0),P527L5013S8O0.box),((527,5013,9,0),P527L5013S9O0.box),((527,5013,10,0),P527L5013S10O0.box),((527,5013,11,0),P527L5013S11O0.box),((527,5013,20,0),P527L5013S20O0.box),((527,5013,21,0),P527L5013S21O0.box),((527,5013,24,0),P527L5013S24O0.box),((527,5013,25,0),P527L5013S25O0.box),((527,5013,26,0),P527L5013S26O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP527L5013S1O0 : source (527,5013,1,0) = some P527L5013S1O0.box := by decide +kernel
theorem sourceP527L5013S2O0 : source (527,5013,2,0) = some P527L5013S2O0.box := by decide +kernel
theorem sourceP527L5013S3O0 : source (527,5013,3,0) = some P527L5013S3O0.box := by decide +kernel
theorem sourceP527L5013S4O0 : source (527,5013,4,0) = some P527L5013S4O0.box := by decide +kernel
theorem sourceP527L5013S5O0 : source (527,5013,5,0) = some P527L5013S5O0.box := by decide +kernel
theorem sourceP527L5013S6O0 : source (527,5013,6,0) = some P527L5013S6O0.box := by decide +kernel
theorem sourceP527L5013S7O0 : source (527,5013,7,0) = some P527L5013S7O0.box := by decide +kernel
theorem sourceP527L5013S8O0 : source (527,5013,8,0) = some P527L5013S8O0.box := by decide +kernel
theorem sourceP527L5013S9O0 : source (527,5013,9,0) = some P527L5013S9O0.box := by decide +kernel
theorem sourceP527L5013S10O0 : source (527,5013,10,0) = some P527L5013S10O0.box := by decide +kernel
theorem sourceP527L5013S11O0 : source (527,5013,11,0) = some P527L5013S11O0.box := by decide +kernel
theorem sourceP527L5013S20O0 : source (527,5013,20,0) = some P527L5013S20O0.box := by decide +kernel
theorem sourceP527L5013S21O0 : source (527,5013,21,0) = some P527L5013S21O0.box := by decide +kernel
theorem sourceP527L5013S24O0 : source (527,5013,24,0) = some P527L5013S24O0.box := by decide +kernel
theorem sourceP527L5013S25O0 : source (527,5013,25,0) = some P527L5013S25O0.box := by decide +kernel
theorem sourceP527L5013S26O0 : source (527,5013,26,0) = some P527L5013S26O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (527,5013,1,0) ∨ k = (527,5013,2,0) ∨ k = (527,5013,3,0) ∨ k = (527,5013,4,0) ∨ k = (527,5013,5,0) ∨ k = (527,5013,6,0) ∨ k = (527,5013,7,0) ∨ k = (527,5013,8,0) ∨ k = (527,5013,9,0) ∨ k = (527,5013,10,0) ∨ k = (527,5013,11,0) ∨ k = (527,5013,20,0) ∨ k = (527,5013,21,0) ∨ k = (527,5013,24,0) ∨ k = (527,5013,25,0) ∨ k = (527,5013,26,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0527.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P527L5013S1O0.box = b := Option.some.inj (sourceP527L5013S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0057.rowP527L5013S1O0 p w inside
  · subst k
    have same : P527L5013S2O0.box = b := Option.some.inj (sourceP527L5013S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0057.rowP527L5013S2O0 p w inside
  · subst k
    have same : P527L5013S3O0.box = b := Option.some.inj (sourceP527L5013S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0057.rowP527L5013S3O0 p w inside
  · subst k
    have same : P527L5013S4O0.box = b := Option.some.inj (sourceP527L5013S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0057.rowP527L5013S4O0 p w inside
  · subst k
    have same : P527L5013S5O0.box = b := Option.some.inj (sourceP527L5013S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0057.rowP527L5013S5O0 p w inside
  · subst k
    have same : P527L5013S6O0.box = b := Option.some.inj (sourceP527L5013S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0057.rowP527L5013S6O0 p w inside
  · subst k
    have same : P527L5013S7O0.box = b := Option.some.inj (sourceP527L5013S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0057.rowP527L5013S7O0 p w inside
  · subst k
    have same : P527L5013S8O0.box = b := Option.some.inj (sourceP527L5013S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0057.rowP527L5013S8O0 p w inside
  · subst k
    have same : P527L5013S9O0.box = b := Option.some.inj (sourceP527L5013S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0057.rowP527L5013S9O0 p w inside
  · subst k
    have same : P527L5013S10O0.box = b := Option.some.inj (sourceP527L5013S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0057.rowP527L5013S10O0 p w inside
  · subst k
    have same : P527L5013S11O0.box = b := Option.some.inj (sourceP527L5013S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0057.rowP527L5013S11O0 p w inside
  · subst k
    have same : P527L5013S20O0.box = b := Option.some.inj (sourceP527L5013S20O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0057.rowP527L5013S20O0 p w inside
  · subst k
    have same : P527L5013S21O0.box = b := Option.some.inj (sourceP527L5013S21O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0057.rowP527L5013S21O0 p w inside
  · subst k
    have same : P527L5013S24O0.box = b := Option.some.inj (sourceP527L5013S24O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0057.rowP527L5013S24O0 p w inside
  · subst k
    have same : P527L5013S25O0.box = b := Option.some.inj (sourceP527L5013S25O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0057.rowP527L5013S25O0 p w inside
  · subst k
    have same : P527L5013S26O0.box = b := Option.some.inj (sourceP527L5013S26O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0057.rowP527L5013S26O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0527Block0057
