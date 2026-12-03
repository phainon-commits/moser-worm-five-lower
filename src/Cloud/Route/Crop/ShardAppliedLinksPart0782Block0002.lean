import Cloud.Route.Crop.AppliedLinksPart0782Block0002
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0782Block0002
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((782,1269,1,0),P782L1269S1O0.box),((782,1269,2,0),P782L1269S2O0.box),((782,1269,3,0),P782L1269S3O0.box),((782,1269,4,0),P782L1269S4O0.box),((782,1269,5,0),P782L1269S5O0.box),((782,1269,6,0),P782L1269S6O0.box),((782,1269,7,0),P782L1269S7O0.box),((782,1269,8,0),P782L1269S8O0.box),((782,1269,9,0),P782L1269S9O0.box),((782,1269,10,0),P782L1269S10O0.box),((782,1269,11,0),P782L1269S11O0.box),((782,1269,12,0),P782L1269S12O0.box),((782,1269,13,0),P782L1269S13O0.box),((782,1269,14,0),P782L1269S14O0.box),((782,1269,15,0),P782L1269S15O0.box),((782,1269,16,0),P782L1269S16O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP782L1269S1O0 : source (782,1269,1,0) = some P782L1269S1O0.box := by decide +kernel
theorem sourceP782L1269S2O0 : source (782,1269,2,0) = some P782L1269S2O0.box := by decide +kernel
theorem sourceP782L1269S3O0 : source (782,1269,3,0) = some P782L1269S3O0.box := by decide +kernel
theorem sourceP782L1269S4O0 : source (782,1269,4,0) = some P782L1269S4O0.box := by decide +kernel
theorem sourceP782L1269S5O0 : source (782,1269,5,0) = some P782L1269S5O0.box := by decide +kernel
theorem sourceP782L1269S6O0 : source (782,1269,6,0) = some P782L1269S6O0.box := by decide +kernel
theorem sourceP782L1269S7O0 : source (782,1269,7,0) = some P782L1269S7O0.box := by decide +kernel
theorem sourceP782L1269S8O0 : source (782,1269,8,0) = some P782L1269S8O0.box := by decide +kernel
theorem sourceP782L1269S9O0 : source (782,1269,9,0) = some P782L1269S9O0.box := by decide +kernel
theorem sourceP782L1269S10O0 : source (782,1269,10,0) = some P782L1269S10O0.box := by decide +kernel
theorem sourceP782L1269S11O0 : source (782,1269,11,0) = some P782L1269S11O0.box := by decide +kernel
theorem sourceP782L1269S12O0 : source (782,1269,12,0) = some P782L1269S12O0.box := by decide +kernel
theorem sourceP782L1269S13O0 : source (782,1269,13,0) = some P782L1269S13O0.box := by decide +kernel
theorem sourceP782L1269S14O0 : source (782,1269,14,0) = some P782L1269S14O0.box := by decide +kernel
theorem sourceP782L1269S15O0 : source (782,1269,15,0) = some P782L1269S15O0.box := by decide +kernel
theorem sourceP782L1269S16O0 : source (782,1269,16,0) = some P782L1269S16O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (782,1269,1,0) ∨ k = (782,1269,2,0) ∨ k = (782,1269,3,0) ∨ k = (782,1269,4,0) ∨ k = (782,1269,5,0) ∨ k = (782,1269,6,0) ∨ k = (782,1269,7,0) ∨ k = (782,1269,8,0) ∨ k = (782,1269,9,0) ∨ k = (782,1269,10,0) ∨ k = (782,1269,11,0) ∨ k = (782,1269,12,0) ∨ k = (782,1269,13,0) ∨ k = (782,1269,14,0) ∨ k = (782,1269,15,0) ∨ k = (782,1269,16,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0782.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P782L1269S1O0.box = b := Option.some.inj (sourceP782L1269S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0782Block0002.rowP782L1269S1O0 p w inside
  · subst k
    have same : P782L1269S2O0.box = b := Option.some.inj (sourceP782L1269S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0782Block0002.rowP782L1269S2O0 p w inside
  · subst k
    have same : P782L1269S3O0.box = b := Option.some.inj (sourceP782L1269S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0782Block0002.rowP782L1269S3O0 p w inside
  · subst k
    have same : P782L1269S4O0.box = b := Option.some.inj (sourceP782L1269S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0782Block0002.rowP782L1269S4O0 p w inside
  · subst k
    have same : P782L1269S5O0.box = b := Option.some.inj (sourceP782L1269S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0782Block0002.rowP782L1269S5O0 p w inside
  · subst k
    have same : P782L1269S6O0.box = b := Option.some.inj (sourceP782L1269S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0782Block0002.rowP782L1269S6O0 p w inside
  · subst k
    have same : P782L1269S7O0.box = b := Option.some.inj (sourceP782L1269S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0782Block0002.rowP782L1269S7O0 p w inside
  · subst k
    have same : P782L1269S8O0.box = b := Option.some.inj (sourceP782L1269S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0782Block0002.rowP782L1269S8O0 p w inside
  · subst k
    have same : P782L1269S9O0.box = b := Option.some.inj (sourceP782L1269S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0782Block0002.rowP782L1269S9O0 p w inside
  · subst k
    have same : P782L1269S10O0.box = b := Option.some.inj (sourceP782L1269S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0782Block0002.rowP782L1269S10O0 p w inside
  · subst k
    have same : P782L1269S11O0.box = b := Option.some.inj (sourceP782L1269S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0782Block0002.rowP782L1269S11O0 p w inside
  · subst k
    have same : P782L1269S12O0.box = b := Option.some.inj (sourceP782L1269S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0782Block0002.rowP782L1269S12O0 p w inside
  · subst k
    have same : P782L1269S13O0.box = b := Option.some.inj (sourceP782L1269S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0782Block0002.rowP782L1269S13O0 p w inside
  · subst k
    have same : P782L1269S14O0.box = b := Option.some.inj (sourceP782L1269S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0782Block0002.rowP782L1269S14O0 p w inside
  · subst k
    have same : P782L1269S15O0.box = b := Option.some.inj (sourceP782L1269S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0782Block0002.rowP782L1269S15O0 p w inside
  · subst k
    have same : P782L1269S16O0.box = b := Option.some.inj (sourceP782L1269S16O0.symm.trans found)
    subst b
    exact AppliedLinksPart0782Block0002.rowP782L1269S16O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0782Block0002
