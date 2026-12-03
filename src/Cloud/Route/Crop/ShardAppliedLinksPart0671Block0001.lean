import Cloud.Route.Crop.AppliedLinksPart0671Block0001
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0671Block0001
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((671,351,5,0),P671L351S5O0.box),((671,351,6,0),P671L351S6O0.box),((671,430,2,0),P671L430S2O0.box),((671,430,3,0),P671L430S3O0.box),((671,430,4,0),P671L430S4O0.box),((671,430,5,0),P671L430S5O0.box),((671,430,6,0),P671L430S6O0.box),((671,430,8,0),P671L430S8O0.box),((671,430,9,0),P671L430S9O0.box),((671,430,11,0),P671L430S11O0.box),((671,430,12,0),P671L430S12O0.box),((671,430,13,0),P671L430S13O0.box),((671,430,14,0),P671L430S14O0.box),((671,430,16,0),P671L430S16O0.box),((671,430,17,0),P671L430S17O0.box),((671,430,18,0),P671L430S18O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP671L351S5O0 : source (671,351,5,0) = some P671L351S5O0.box := by decide +kernel
theorem sourceP671L351S6O0 : source (671,351,6,0) = some P671L351S6O0.box := by decide +kernel
theorem sourceP671L430S2O0 : source (671,430,2,0) = some P671L430S2O0.box := by decide +kernel
theorem sourceP671L430S3O0 : source (671,430,3,0) = some P671L430S3O0.box := by decide +kernel
theorem sourceP671L430S4O0 : source (671,430,4,0) = some P671L430S4O0.box := by decide +kernel
theorem sourceP671L430S5O0 : source (671,430,5,0) = some P671L430S5O0.box := by decide +kernel
theorem sourceP671L430S6O0 : source (671,430,6,0) = some P671L430S6O0.box := by decide +kernel
theorem sourceP671L430S8O0 : source (671,430,8,0) = some P671L430S8O0.box := by decide +kernel
theorem sourceP671L430S9O0 : source (671,430,9,0) = some P671L430S9O0.box := by decide +kernel
theorem sourceP671L430S11O0 : source (671,430,11,0) = some P671L430S11O0.box := by decide +kernel
theorem sourceP671L430S12O0 : source (671,430,12,0) = some P671L430S12O0.box := by decide +kernel
theorem sourceP671L430S13O0 : source (671,430,13,0) = some P671L430S13O0.box := by decide +kernel
theorem sourceP671L430S14O0 : source (671,430,14,0) = some P671L430S14O0.box := by decide +kernel
theorem sourceP671L430S16O0 : source (671,430,16,0) = some P671L430S16O0.box := by decide +kernel
theorem sourceP671L430S17O0 : source (671,430,17,0) = some P671L430S17O0.box := by decide +kernel
theorem sourceP671L430S18O0 : source (671,430,18,0) = some P671L430S18O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (671,351,5,0) ∨ k = (671,351,6,0) ∨ k = (671,430,2,0) ∨ k = (671,430,3,0) ∨ k = (671,430,4,0) ∨ k = (671,430,5,0) ∨ k = (671,430,6,0) ∨ k = (671,430,8,0) ∨ k = (671,430,9,0) ∨ k = (671,430,11,0) ∨ k = (671,430,12,0) ∨ k = (671,430,13,0) ∨ k = (671,430,14,0) ∨ k = (671,430,16,0) ∨ k = (671,430,17,0) ∨ k = (671,430,18,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0671.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P671L351S5O0.box = b := Option.some.inj (sourceP671L351S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0671Block0001.rowP671L351S5O0 p w inside
  · subst k
    have same : P671L351S6O0.box = b := Option.some.inj (sourceP671L351S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0671Block0001.rowP671L351S6O0 p w inside
  · subst k
    have same : P671L430S2O0.box = b := Option.some.inj (sourceP671L430S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0671Block0001.rowP671L430S2O0 p w inside
  · subst k
    have same : P671L430S3O0.box = b := Option.some.inj (sourceP671L430S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0671Block0001.rowP671L430S3O0 p w inside
  · subst k
    have same : P671L430S4O0.box = b := Option.some.inj (sourceP671L430S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0671Block0001.rowP671L430S4O0 p w inside
  · subst k
    have same : P671L430S5O0.box = b := Option.some.inj (sourceP671L430S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0671Block0001.rowP671L430S5O0 p w inside
  · subst k
    have same : P671L430S6O0.box = b := Option.some.inj (sourceP671L430S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0671Block0001.rowP671L430S6O0 p w inside
  · subst k
    have same : P671L430S8O0.box = b := Option.some.inj (sourceP671L430S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0671Block0001.rowP671L430S8O0 p w inside
  · subst k
    have same : P671L430S9O0.box = b := Option.some.inj (sourceP671L430S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0671Block0001.rowP671L430S9O0 p w inside
  · subst k
    have same : P671L430S11O0.box = b := Option.some.inj (sourceP671L430S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0671Block0001.rowP671L430S11O0 p w inside
  · subst k
    have same : P671L430S12O0.box = b := Option.some.inj (sourceP671L430S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0671Block0001.rowP671L430S12O0 p w inside
  · subst k
    have same : P671L430S13O0.box = b := Option.some.inj (sourceP671L430S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0671Block0001.rowP671L430S13O0 p w inside
  · subst k
    have same : P671L430S14O0.box = b := Option.some.inj (sourceP671L430S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0671Block0001.rowP671L430S14O0 p w inside
  · subst k
    have same : P671L430S16O0.box = b := Option.some.inj (sourceP671L430S16O0.symm.trans found)
    subst b
    exact AppliedLinksPart0671Block0001.rowP671L430S16O0 p w inside
  · subst k
    have same : P671L430S17O0.box = b := Option.some.inj (sourceP671L430S17O0.symm.trans found)
    subst b
    exact AppliedLinksPart0671Block0001.rowP671L430S17O0 p w inside
  · subst k
    have same : P671L430S18O0.box = b := Option.some.inj (sourceP671L430S18O0.symm.trans found)
    subst b
    exact AppliedLinksPart0671Block0001.rowP671L430S18O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0671Block0001
