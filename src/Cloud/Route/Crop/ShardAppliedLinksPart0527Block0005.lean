import Cloud.Route.Crop.AppliedLinksPart0527Block0005
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0527Block0005
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((527,555,1,0),P527L555S1O0.box),((527,555,2,0),P527L555S2O0.box),((527,555,3,0),P527L555S3O0.box),((527,555,4,0),P527L555S4O0.box),((527,555,5,0),P527L555S5O0.box),((527,555,6,0),P527L555S6O0.box),((527,555,9,0),P527L555S9O0.box),((527,555,12,0),P527L555S12O0.box),((527,555,13,0),P527L555S13O0.box),((527,555,14,0),P527L555S14O0.box),((527,555,15,0),P527L555S15O0.box),((527,555,16,0),P527L555S16O0.box),((527,555,20,0),P527L555S20O0.box),((527,555,26,0),P527L555S26O0.box),((527,560,0,0),P527L560S0O0.box),((527,560,1,0),P527L560S1O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP527L555S1O0 : source (527,555,1,0) = some P527L555S1O0.box := by decide +kernel
theorem sourceP527L555S2O0 : source (527,555,2,0) = some P527L555S2O0.box := by decide +kernel
theorem sourceP527L555S3O0 : source (527,555,3,0) = some P527L555S3O0.box := by decide +kernel
theorem sourceP527L555S4O0 : source (527,555,4,0) = some P527L555S4O0.box := by decide +kernel
theorem sourceP527L555S5O0 : source (527,555,5,0) = some P527L555S5O0.box := by decide +kernel
theorem sourceP527L555S6O0 : source (527,555,6,0) = some P527L555S6O0.box := by decide +kernel
theorem sourceP527L555S9O0 : source (527,555,9,0) = some P527L555S9O0.box := by decide +kernel
theorem sourceP527L555S12O0 : source (527,555,12,0) = some P527L555S12O0.box := by decide +kernel
theorem sourceP527L555S13O0 : source (527,555,13,0) = some P527L555S13O0.box := by decide +kernel
theorem sourceP527L555S14O0 : source (527,555,14,0) = some P527L555S14O0.box := by decide +kernel
theorem sourceP527L555S15O0 : source (527,555,15,0) = some P527L555S15O0.box := by decide +kernel
theorem sourceP527L555S16O0 : source (527,555,16,0) = some P527L555S16O0.box := by decide +kernel
theorem sourceP527L555S20O0 : source (527,555,20,0) = some P527L555S20O0.box := by decide +kernel
theorem sourceP527L555S26O0 : source (527,555,26,0) = some P527L555S26O0.box := by decide +kernel
theorem sourceP527L560S0O0 : source (527,560,0,0) = some P527L560S0O0.box := by decide +kernel
theorem sourceP527L560S1O0 : source (527,560,1,0) = some P527L560S1O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (527,555,1,0) ∨ k = (527,555,2,0) ∨ k = (527,555,3,0) ∨ k = (527,555,4,0) ∨ k = (527,555,5,0) ∨ k = (527,555,6,0) ∨ k = (527,555,9,0) ∨ k = (527,555,12,0) ∨ k = (527,555,13,0) ∨ k = (527,555,14,0) ∨ k = (527,555,15,0) ∨ k = (527,555,16,0) ∨ k = (527,555,20,0) ∨ k = (527,555,26,0) ∨ k = (527,560,0,0) ∨ k = (527,560,1,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0527.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P527L555S1O0.box = b := Option.some.inj (sourceP527L555S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0005.rowP527L555S1O0 p w inside
  · subst k
    have same : P527L555S2O0.box = b := Option.some.inj (sourceP527L555S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0005.rowP527L555S2O0 p w inside
  · subst k
    have same : P527L555S3O0.box = b := Option.some.inj (sourceP527L555S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0005.rowP527L555S3O0 p w inside
  · subst k
    have same : P527L555S4O0.box = b := Option.some.inj (sourceP527L555S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0005.rowP527L555S4O0 p w inside
  · subst k
    have same : P527L555S5O0.box = b := Option.some.inj (sourceP527L555S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0005.rowP527L555S5O0 p w inside
  · subst k
    have same : P527L555S6O0.box = b := Option.some.inj (sourceP527L555S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0005.rowP527L555S6O0 p w inside
  · subst k
    have same : P527L555S9O0.box = b := Option.some.inj (sourceP527L555S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0005.rowP527L555S9O0 p w inside
  · subst k
    have same : P527L555S12O0.box = b := Option.some.inj (sourceP527L555S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0005.rowP527L555S12O0 p w inside
  · subst k
    have same : P527L555S13O0.box = b := Option.some.inj (sourceP527L555S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0005.rowP527L555S13O0 p w inside
  · subst k
    have same : P527L555S14O0.box = b := Option.some.inj (sourceP527L555S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0005.rowP527L555S14O0 p w inside
  · subst k
    have same : P527L555S15O0.box = b := Option.some.inj (sourceP527L555S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0005.rowP527L555S15O0 p w inside
  · subst k
    have same : P527L555S16O0.box = b := Option.some.inj (sourceP527L555S16O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0005.rowP527L555S16O0 p w inside
  · subst k
    have same : P527L555S20O0.box = b := Option.some.inj (sourceP527L555S20O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0005.rowP527L555S20O0 p w inside
  · subst k
    have same : P527L555S26O0.box = b := Option.some.inj (sourceP527L555S26O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0005.rowP527L555S26O0 p w inside
  · subst k
    have same : P527L560S0O0.box = b := Option.some.inj (sourceP527L560S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0005.rowP527L560S0O0 p w inside
  · subst k
    have same : P527L560S1O0.box = b := Option.some.inj (sourceP527L560S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0005.rowP527L560S1O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0527Block0005
