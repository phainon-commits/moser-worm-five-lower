import Cloud.Route.Crop.AppliedLinksPart1020Block0000
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart1020Block0000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((1020,24,3,0),P1020L24S3O0.box),((1020,24,6,0),P1020L24S6O0.box),((1020,24,8,0),P1020L24S8O0.box),((1020,24,10,0),P1020L24S10O0.box),((1020,24,12,0),P1020L24S12O0.box),((1020,24,14,0),P1020L24S14O0.box),((1020,24,16,0),P1020L24S16O0.box),((1020,47,1,0),P1020L47S1O0.box),((1020,47,2,0),P1020L47S2O0.box),((1020,47,3,0),P1020L47S3O0.box),((1020,47,4,0),P1020L47S4O0.box),((1020,47,5,0),P1020L47S5O0.box),((1020,47,6,0),P1020L47S6O0.box),((1020,47,7,0),P1020L47S7O0.box),((1020,47,8,0),P1020L47S8O0.box),((1020,47,9,0),P1020L47S9O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP1020L24S3O0 : source (1020,24,3,0) = some P1020L24S3O0.box := by decide +kernel
theorem sourceP1020L24S6O0 : source (1020,24,6,0) = some P1020L24S6O0.box := by decide +kernel
theorem sourceP1020L24S8O0 : source (1020,24,8,0) = some P1020L24S8O0.box := by decide +kernel
theorem sourceP1020L24S10O0 : source (1020,24,10,0) = some P1020L24S10O0.box := by decide +kernel
theorem sourceP1020L24S12O0 : source (1020,24,12,0) = some P1020L24S12O0.box := by decide +kernel
theorem sourceP1020L24S14O0 : source (1020,24,14,0) = some P1020L24S14O0.box := by decide +kernel
theorem sourceP1020L24S16O0 : source (1020,24,16,0) = some P1020L24S16O0.box := by decide +kernel
theorem sourceP1020L47S1O0 : source (1020,47,1,0) = some P1020L47S1O0.box := by decide +kernel
theorem sourceP1020L47S2O0 : source (1020,47,2,0) = some P1020L47S2O0.box := by decide +kernel
theorem sourceP1020L47S3O0 : source (1020,47,3,0) = some P1020L47S3O0.box := by decide +kernel
theorem sourceP1020L47S4O0 : source (1020,47,4,0) = some P1020L47S4O0.box := by decide +kernel
theorem sourceP1020L47S5O0 : source (1020,47,5,0) = some P1020L47S5O0.box := by decide +kernel
theorem sourceP1020L47S6O0 : source (1020,47,6,0) = some P1020L47S6O0.box := by decide +kernel
theorem sourceP1020L47S7O0 : source (1020,47,7,0) = some P1020L47S7O0.box := by decide +kernel
theorem sourceP1020L47S8O0 : source (1020,47,8,0) = some P1020L47S8O0.box := by decide +kernel
theorem sourceP1020L47S9O0 : source (1020,47,9,0) = some P1020L47S9O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (1020,24,3,0) ∨ k = (1020,24,6,0) ∨ k = (1020,24,8,0) ∨ k = (1020,24,10,0) ∨ k = (1020,24,12,0) ∨ k = (1020,24,14,0) ∨ k = (1020,24,16,0) ∨ k = (1020,47,1,0) ∨ k = (1020,47,2,0) ∨ k = (1020,47,3,0) ∨ k = (1020,47,4,0) ∨ k = (1020,47,5,0) ∨ k = (1020,47,6,0) ∨ k = (1020,47,7,0) ∨ k = (1020,47,8,0) ∨ k = (1020,47,9,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target1020.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P1020L24S3O0.box = b := Option.some.inj (sourceP1020L24S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart1020Block0000.rowP1020L24S3O0 p w inside
  · subst k
    have same : P1020L24S6O0.box = b := Option.some.inj (sourceP1020L24S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart1020Block0000.rowP1020L24S6O0 p w inside
  · subst k
    have same : P1020L24S8O0.box = b := Option.some.inj (sourceP1020L24S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart1020Block0000.rowP1020L24S8O0 p w inside
  · subst k
    have same : P1020L24S10O0.box = b := Option.some.inj (sourceP1020L24S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart1020Block0000.rowP1020L24S10O0 p w inside
  · subst k
    have same : P1020L24S12O0.box = b := Option.some.inj (sourceP1020L24S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart1020Block0000.rowP1020L24S12O0 p w inside
  · subst k
    have same : P1020L24S14O0.box = b := Option.some.inj (sourceP1020L24S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart1020Block0000.rowP1020L24S14O0 p w inside
  · subst k
    have same : P1020L24S16O0.box = b := Option.some.inj (sourceP1020L24S16O0.symm.trans found)
    subst b
    exact AppliedLinksPart1020Block0000.rowP1020L24S16O0 p w inside
  · subst k
    have same : P1020L47S1O0.box = b := Option.some.inj (sourceP1020L47S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart1020Block0000.rowP1020L47S1O0 p w inside
  · subst k
    have same : P1020L47S2O0.box = b := Option.some.inj (sourceP1020L47S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart1020Block0000.rowP1020L47S2O0 p w inside
  · subst k
    have same : P1020L47S3O0.box = b := Option.some.inj (sourceP1020L47S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart1020Block0000.rowP1020L47S3O0 p w inside
  · subst k
    have same : P1020L47S4O0.box = b := Option.some.inj (sourceP1020L47S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart1020Block0000.rowP1020L47S4O0 p w inside
  · subst k
    have same : P1020L47S5O0.box = b := Option.some.inj (sourceP1020L47S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart1020Block0000.rowP1020L47S5O0 p w inside
  · subst k
    have same : P1020L47S6O0.box = b := Option.some.inj (sourceP1020L47S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart1020Block0000.rowP1020L47S6O0 p w inside
  · subst k
    have same : P1020L47S7O0.box = b := Option.some.inj (sourceP1020L47S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart1020Block0000.rowP1020L47S7O0 p w inside
  · subst k
    have same : P1020L47S8O0.box = b := Option.some.inj (sourceP1020L47S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart1020Block0000.rowP1020L47S8O0 p w inside
  · subst k
    have same : P1020L47S9O0.box = b := Option.some.inj (sourceP1020L47S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart1020Block0000.rowP1020L47S9O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart1020Block0000
