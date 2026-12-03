import Cloud.Route.Crop.AppliedLinksPart0527Block0006
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0527Block0006
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((527,560,2,0),P527L560S2O0.box),((527,560,3,0),P527L560S3O0.box),((527,560,4,0),P527L560S4O0.box),((527,560,5,0),P527L560S5O0.box),((527,560,6,0),P527L560S6O0.box),((527,560,7,0),P527L560S7O0.box),((527,560,8,0),P527L560S8O0.box),((527,585,0,0),P527L585S0O0.box),((527,585,1,0),P527L585S1O0.box),((527,585,2,0),P527L585S2O0.box),((527,585,3,0),P527L585S3O0.box),((527,585,4,0),P527L585S4O0.box),((527,585,6,0),P527L585S6O0.box),((527,585,7,0),P527L585S7O0.box),((527,585,9,0),P527L585S9O0.box),((527,585,16,0),P527L585S16O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP527L560S2O0 : source (527,560,2,0) = some P527L560S2O0.box := by decide +kernel
theorem sourceP527L560S3O0 : source (527,560,3,0) = some P527L560S3O0.box := by decide +kernel
theorem sourceP527L560S4O0 : source (527,560,4,0) = some P527L560S4O0.box := by decide +kernel
theorem sourceP527L560S5O0 : source (527,560,5,0) = some P527L560S5O0.box := by decide +kernel
theorem sourceP527L560S6O0 : source (527,560,6,0) = some P527L560S6O0.box := by decide +kernel
theorem sourceP527L560S7O0 : source (527,560,7,0) = some P527L560S7O0.box := by decide +kernel
theorem sourceP527L560S8O0 : source (527,560,8,0) = some P527L560S8O0.box := by decide +kernel
theorem sourceP527L585S0O0 : source (527,585,0,0) = some P527L585S0O0.box := by decide +kernel
theorem sourceP527L585S1O0 : source (527,585,1,0) = some P527L585S1O0.box := by decide +kernel
theorem sourceP527L585S2O0 : source (527,585,2,0) = some P527L585S2O0.box := by decide +kernel
theorem sourceP527L585S3O0 : source (527,585,3,0) = some P527L585S3O0.box := by decide +kernel
theorem sourceP527L585S4O0 : source (527,585,4,0) = some P527L585S4O0.box := by decide +kernel
theorem sourceP527L585S6O0 : source (527,585,6,0) = some P527L585S6O0.box := by decide +kernel
theorem sourceP527L585S7O0 : source (527,585,7,0) = some P527L585S7O0.box := by decide +kernel
theorem sourceP527L585S9O0 : source (527,585,9,0) = some P527L585S9O0.box := by decide +kernel
theorem sourceP527L585S16O0 : source (527,585,16,0) = some P527L585S16O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (527,560,2,0) ∨ k = (527,560,3,0) ∨ k = (527,560,4,0) ∨ k = (527,560,5,0) ∨ k = (527,560,6,0) ∨ k = (527,560,7,0) ∨ k = (527,560,8,0) ∨ k = (527,585,0,0) ∨ k = (527,585,1,0) ∨ k = (527,585,2,0) ∨ k = (527,585,3,0) ∨ k = (527,585,4,0) ∨ k = (527,585,6,0) ∨ k = (527,585,7,0) ∨ k = (527,585,9,0) ∨ k = (527,585,16,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0527.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P527L560S2O0.box = b := Option.some.inj (sourceP527L560S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0006.rowP527L560S2O0 p w inside
  · subst k
    have same : P527L560S3O0.box = b := Option.some.inj (sourceP527L560S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0006.rowP527L560S3O0 p w inside
  · subst k
    have same : P527L560S4O0.box = b := Option.some.inj (sourceP527L560S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0006.rowP527L560S4O0 p w inside
  · subst k
    have same : P527L560S5O0.box = b := Option.some.inj (sourceP527L560S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0006.rowP527L560S5O0 p w inside
  · subst k
    have same : P527L560S6O0.box = b := Option.some.inj (sourceP527L560S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0006.rowP527L560S6O0 p w inside
  · subst k
    have same : P527L560S7O0.box = b := Option.some.inj (sourceP527L560S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0006.rowP527L560S7O0 p w inside
  · subst k
    have same : P527L560S8O0.box = b := Option.some.inj (sourceP527L560S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0006.rowP527L560S8O0 p w inside
  · subst k
    have same : P527L585S0O0.box = b := Option.some.inj (sourceP527L585S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0006.rowP527L585S0O0 p w inside
  · subst k
    have same : P527L585S1O0.box = b := Option.some.inj (sourceP527L585S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0006.rowP527L585S1O0 p w inside
  · subst k
    have same : P527L585S2O0.box = b := Option.some.inj (sourceP527L585S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0006.rowP527L585S2O0 p w inside
  · subst k
    have same : P527L585S3O0.box = b := Option.some.inj (sourceP527L585S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0006.rowP527L585S3O0 p w inside
  · subst k
    have same : P527L585S4O0.box = b := Option.some.inj (sourceP527L585S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0006.rowP527L585S4O0 p w inside
  · subst k
    have same : P527L585S6O0.box = b := Option.some.inj (sourceP527L585S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0006.rowP527L585S6O0 p w inside
  · subst k
    have same : P527L585S7O0.box = b := Option.some.inj (sourceP527L585S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0006.rowP527L585S7O0 p w inside
  · subst k
    have same : P527L585S9O0.box = b := Option.some.inj (sourceP527L585S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0006.rowP527L585S9O0 p w inside
  · subst k
    have same : P527L585S16O0.box = b := Option.some.inj (sourceP527L585S16O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0006.rowP527L585S16O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0527Block0006
