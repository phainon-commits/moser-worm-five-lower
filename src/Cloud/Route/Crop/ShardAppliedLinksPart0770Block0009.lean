import Cloud.Route.Crop.AppliedLinksPart0770Block0009
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0770Block0009
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((770,4752,3,0),P770L4752S3O0.box),((770,4752,4,0),P770L4752S4O0.box),((770,4752,5,0),P770L4752S5O0.box),((770,4752,6,0),P770L4752S6O0.box),((770,4752,7,0),P770L4752S7O0.box),((770,4752,8,0),P770L4752S8O0.box),((770,4752,9,0),P770L4752S9O0.box),((770,4752,10,0),P770L4752S10O0.box),((770,4752,11,0),P770L4752S11O0.box),((770,4752,12,0),P770L4752S12O0.box),((770,4752,14,0),P770L4752S14O0.box),((770,4752,15,0),P770L4752S15O0.box),((770,4752,16,0),P770L4752S16O0.box),((770,4752,17,0),P770L4752S17O0.box),((770,4823,4,0),P770L4823S4O0.box),((770,4823,5,0),P770L4823S5O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP770L4752S3O0 : source (770,4752,3,0) = some P770L4752S3O0.box := by decide +kernel
theorem sourceP770L4752S4O0 : source (770,4752,4,0) = some P770L4752S4O0.box := by decide +kernel
theorem sourceP770L4752S5O0 : source (770,4752,5,0) = some P770L4752S5O0.box := by decide +kernel
theorem sourceP770L4752S6O0 : source (770,4752,6,0) = some P770L4752S6O0.box := by decide +kernel
theorem sourceP770L4752S7O0 : source (770,4752,7,0) = some P770L4752S7O0.box := by decide +kernel
theorem sourceP770L4752S8O0 : source (770,4752,8,0) = some P770L4752S8O0.box := by decide +kernel
theorem sourceP770L4752S9O0 : source (770,4752,9,0) = some P770L4752S9O0.box := by decide +kernel
theorem sourceP770L4752S10O0 : source (770,4752,10,0) = some P770L4752S10O0.box := by decide +kernel
theorem sourceP770L4752S11O0 : source (770,4752,11,0) = some P770L4752S11O0.box := by decide +kernel
theorem sourceP770L4752S12O0 : source (770,4752,12,0) = some P770L4752S12O0.box := by decide +kernel
theorem sourceP770L4752S14O0 : source (770,4752,14,0) = some P770L4752S14O0.box := by decide +kernel
theorem sourceP770L4752S15O0 : source (770,4752,15,0) = some P770L4752S15O0.box := by decide +kernel
theorem sourceP770L4752S16O0 : source (770,4752,16,0) = some P770L4752S16O0.box := by decide +kernel
theorem sourceP770L4752S17O0 : source (770,4752,17,0) = some P770L4752S17O0.box := by decide +kernel
theorem sourceP770L4823S4O0 : source (770,4823,4,0) = some P770L4823S4O0.box := by decide +kernel
theorem sourceP770L4823S5O0 : source (770,4823,5,0) = some P770L4823S5O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (770,4752,3,0) ∨ k = (770,4752,4,0) ∨ k = (770,4752,5,0) ∨ k = (770,4752,6,0) ∨ k = (770,4752,7,0) ∨ k = (770,4752,8,0) ∨ k = (770,4752,9,0) ∨ k = (770,4752,10,0) ∨ k = (770,4752,11,0) ∨ k = (770,4752,12,0) ∨ k = (770,4752,14,0) ∨ k = (770,4752,15,0) ∨ k = (770,4752,16,0) ∨ k = (770,4752,17,0) ∨ k = (770,4823,4,0) ∨ k = (770,4823,5,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0770.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P770L4752S3O0.box = b := Option.some.inj (sourceP770L4752S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0009.rowP770L4752S3O0 p w inside
  · subst k
    have same : P770L4752S4O0.box = b := Option.some.inj (sourceP770L4752S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0009.rowP770L4752S4O0 p w inside
  · subst k
    have same : P770L4752S5O0.box = b := Option.some.inj (sourceP770L4752S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0009.rowP770L4752S5O0 p w inside
  · subst k
    have same : P770L4752S6O0.box = b := Option.some.inj (sourceP770L4752S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0009.rowP770L4752S6O0 p w inside
  · subst k
    have same : P770L4752S7O0.box = b := Option.some.inj (sourceP770L4752S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0009.rowP770L4752S7O0 p w inside
  · subst k
    have same : P770L4752S8O0.box = b := Option.some.inj (sourceP770L4752S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0009.rowP770L4752S8O0 p w inside
  · subst k
    have same : P770L4752S9O0.box = b := Option.some.inj (sourceP770L4752S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0009.rowP770L4752S9O0 p w inside
  · subst k
    have same : P770L4752S10O0.box = b := Option.some.inj (sourceP770L4752S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0009.rowP770L4752S10O0 p w inside
  · subst k
    have same : P770L4752S11O0.box = b := Option.some.inj (sourceP770L4752S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0009.rowP770L4752S11O0 p w inside
  · subst k
    have same : P770L4752S12O0.box = b := Option.some.inj (sourceP770L4752S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0009.rowP770L4752S12O0 p w inside
  · subst k
    have same : P770L4752S14O0.box = b := Option.some.inj (sourceP770L4752S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0009.rowP770L4752S14O0 p w inside
  · subst k
    have same : P770L4752S15O0.box = b := Option.some.inj (sourceP770L4752S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0009.rowP770L4752S15O0 p w inside
  · subst k
    have same : P770L4752S16O0.box = b := Option.some.inj (sourceP770L4752S16O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0009.rowP770L4752S16O0 p w inside
  · subst k
    have same : P770L4752S17O0.box = b := Option.some.inj (sourceP770L4752S17O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0009.rowP770L4752S17O0 p w inside
  · subst k
    have same : P770L4823S4O0.box = b := Option.some.inj (sourceP770L4823S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0009.rowP770L4823S4O0 p w inside
  · subst k
    have same : P770L4823S5O0.box = b := Option.some.inj (sourceP770L4823S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0009.rowP770L4823S5O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0770Block0009
