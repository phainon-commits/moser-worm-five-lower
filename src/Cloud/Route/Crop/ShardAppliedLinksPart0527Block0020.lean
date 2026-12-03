import Cloud.Route.Crop.AppliedLinksPart0527Block0020
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0527Block0020
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((527,2241,3,0),P527L2241S3O0.box),((527,2241,4,0),P527L2241S4O0.box),((527,2241,5,0),P527L2241S5O0.box),((527,2241,6,0),P527L2241S6O0.box),((527,2241,7,0),P527L2241S7O0.box),((527,2241,8,0),P527L2241S8O0.box),((527,2241,9,0),P527L2241S9O0.box),((527,2241,10,0),P527L2241S10O0.box),((527,2241,11,0),P527L2241S11O0.box),((527,2241,12,0),P527L2241S12O0.box),((527,2242,0,0),P527L2242S0O0.box),((527,2242,7,0),P527L2242S7O0.box),((527,2242,8,0),P527L2242S8O0.box),((527,2242,11,0),P527L2242S11O0.box),((527,2242,13,0),P527L2242S13O0.box),((527,2242,14,0),P527L2242S14O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP527L2241S3O0 : source (527,2241,3,0) = some P527L2241S3O0.box := by decide +kernel
theorem sourceP527L2241S4O0 : source (527,2241,4,0) = some P527L2241S4O0.box := by decide +kernel
theorem sourceP527L2241S5O0 : source (527,2241,5,0) = some P527L2241S5O0.box := by decide +kernel
theorem sourceP527L2241S6O0 : source (527,2241,6,0) = some P527L2241S6O0.box := by decide +kernel
theorem sourceP527L2241S7O0 : source (527,2241,7,0) = some P527L2241S7O0.box := by decide +kernel
theorem sourceP527L2241S8O0 : source (527,2241,8,0) = some P527L2241S8O0.box := by decide +kernel
theorem sourceP527L2241S9O0 : source (527,2241,9,0) = some P527L2241S9O0.box := by decide +kernel
theorem sourceP527L2241S10O0 : source (527,2241,10,0) = some P527L2241S10O0.box := by decide +kernel
theorem sourceP527L2241S11O0 : source (527,2241,11,0) = some P527L2241S11O0.box := by decide +kernel
theorem sourceP527L2241S12O0 : source (527,2241,12,0) = some P527L2241S12O0.box := by decide +kernel
theorem sourceP527L2242S0O0 : source (527,2242,0,0) = some P527L2242S0O0.box := by decide +kernel
theorem sourceP527L2242S7O0 : source (527,2242,7,0) = some P527L2242S7O0.box := by decide +kernel
theorem sourceP527L2242S8O0 : source (527,2242,8,0) = some P527L2242S8O0.box := by decide +kernel
theorem sourceP527L2242S11O0 : source (527,2242,11,0) = some P527L2242S11O0.box := by decide +kernel
theorem sourceP527L2242S13O0 : source (527,2242,13,0) = some P527L2242S13O0.box := by decide +kernel
theorem sourceP527L2242S14O0 : source (527,2242,14,0) = some P527L2242S14O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (527,2241,3,0) ∨ k = (527,2241,4,0) ∨ k = (527,2241,5,0) ∨ k = (527,2241,6,0) ∨ k = (527,2241,7,0) ∨ k = (527,2241,8,0) ∨ k = (527,2241,9,0) ∨ k = (527,2241,10,0) ∨ k = (527,2241,11,0) ∨ k = (527,2241,12,0) ∨ k = (527,2242,0,0) ∨ k = (527,2242,7,0) ∨ k = (527,2242,8,0) ∨ k = (527,2242,11,0) ∨ k = (527,2242,13,0) ∨ k = (527,2242,14,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0527.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P527L2241S3O0.box = b := Option.some.inj (sourceP527L2241S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0020.rowP527L2241S3O0 p w inside
  · subst k
    have same : P527L2241S4O0.box = b := Option.some.inj (sourceP527L2241S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0020.rowP527L2241S4O0 p w inside
  · subst k
    have same : P527L2241S5O0.box = b := Option.some.inj (sourceP527L2241S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0020.rowP527L2241S5O0 p w inside
  · subst k
    have same : P527L2241S6O0.box = b := Option.some.inj (sourceP527L2241S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0020.rowP527L2241S6O0 p w inside
  · subst k
    have same : P527L2241S7O0.box = b := Option.some.inj (sourceP527L2241S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0020.rowP527L2241S7O0 p w inside
  · subst k
    have same : P527L2241S8O0.box = b := Option.some.inj (sourceP527L2241S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0020.rowP527L2241S8O0 p w inside
  · subst k
    have same : P527L2241S9O0.box = b := Option.some.inj (sourceP527L2241S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0020.rowP527L2241S9O0 p w inside
  · subst k
    have same : P527L2241S10O0.box = b := Option.some.inj (sourceP527L2241S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0020.rowP527L2241S10O0 p w inside
  · subst k
    have same : P527L2241S11O0.box = b := Option.some.inj (sourceP527L2241S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0020.rowP527L2241S11O0 p w inside
  · subst k
    have same : P527L2241S12O0.box = b := Option.some.inj (sourceP527L2241S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0020.rowP527L2241S12O0 p w inside
  · subst k
    have same : P527L2242S0O0.box = b := Option.some.inj (sourceP527L2242S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0020.rowP527L2242S0O0 p w inside
  · subst k
    have same : P527L2242S7O0.box = b := Option.some.inj (sourceP527L2242S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0020.rowP527L2242S7O0 p w inside
  · subst k
    have same : P527L2242S8O0.box = b := Option.some.inj (sourceP527L2242S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0020.rowP527L2242S8O0 p w inside
  · subst k
    have same : P527L2242S11O0.box = b := Option.some.inj (sourceP527L2242S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0020.rowP527L2242S11O0 p w inside
  · subst k
    have same : P527L2242S13O0.box = b := Option.some.inj (sourceP527L2242S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0020.rowP527L2242S13O0 p w inside
  · subst k
    have same : P527L2242S14O0.box = b := Option.some.inj (sourceP527L2242S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0020.rowP527L2242S14O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0527Block0020
