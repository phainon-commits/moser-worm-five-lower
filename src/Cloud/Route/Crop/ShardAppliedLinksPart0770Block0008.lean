import Cloud.Route.Crop.AppliedLinksPart0770Block0008
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0770Block0008
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((770,4274,4,0),P770L4274S4O0.box),((770,4274,5,0),P770L4274S5O0.box),((770,4274,6,0),P770L4274S6O0.box),((770,4274,7,0),P770L4274S7O0.box),((770,4274,8,0),P770L4274S8O0.box),((770,4274,9,0),P770L4274S9O0.box),((770,4608,2,0),P770L4608S2O0.box),((770,4608,3,0),P770L4608S3O0.box),((770,4608,5,0),P770L4608S5O0.box),((770,4695,3,0),P770L4695S3O0.box),((770,4695,4,0),P770L4695S4O0.box),((770,4695,5,0),P770L4695S5O0.box),((770,4695,6,0),P770L4695S6O0.box),((770,4722,5,0),P770L4722S5O0.box),((770,4722,6,0),P770L4722S6O0.box),((770,4722,7,0),P770L4722S7O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP770L4274S4O0 : source (770,4274,4,0) = some P770L4274S4O0.box := by decide +kernel
theorem sourceP770L4274S5O0 : source (770,4274,5,0) = some P770L4274S5O0.box := by decide +kernel
theorem sourceP770L4274S6O0 : source (770,4274,6,0) = some P770L4274S6O0.box := by decide +kernel
theorem sourceP770L4274S7O0 : source (770,4274,7,0) = some P770L4274S7O0.box := by decide +kernel
theorem sourceP770L4274S8O0 : source (770,4274,8,0) = some P770L4274S8O0.box := by decide +kernel
theorem sourceP770L4274S9O0 : source (770,4274,9,0) = some P770L4274S9O0.box := by decide +kernel
theorem sourceP770L4608S2O0 : source (770,4608,2,0) = some P770L4608S2O0.box := by decide +kernel
theorem sourceP770L4608S3O0 : source (770,4608,3,0) = some P770L4608S3O0.box := by decide +kernel
theorem sourceP770L4608S5O0 : source (770,4608,5,0) = some P770L4608S5O0.box := by decide +kernel
theorem sourceP770L4695S3O0 : source (770,4695,3,0) = some P770L4695S3O0.box := by decide +kernel
theorem sourceP770L4695S4O0 : source (770,4695,4,0) = some P770L4695S4O0.box := by decide +kernel
theorem sourceP770L4695S5O0 : source (770,4695,5,0) = some P770L4695S5O0.box := by decide +kernel
theorem sourceP770L4695S6O0 : source (770,4695,6,0) = some P770L4695S6O0.box := by decide +kernel
theorem sourceP770L4722S5O0 : source (770,4722,5,0) = some P770L4722S5O0.box := by decide +kernel
theorem sourceP770L4722S6O0 : source (770,4722,6,0) = some P770L4722S6O0.box := by decide +kernel
theorem sourceP770L4722S7O0 : source (770,4722,7,0) = some P770L4722S7O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (770,4274,4,0) ∨ k = (770,4274,5,0) ∨ k = (770,4274,6,0) ∨ k = (770,4274,7,0) ∨ k = (770,4274,8,0) ∨ k = (770,4274,9,0) ∨ k = (770,4608,2,0) ∨ k = (770,4608,3,0) ∨ k = (770,4608,5,0) ∨ k = (770,4695,3,0) ∨ k = (770,4695,4,0) ∨ k = (770,4695,5,0) ∨ k = (770,4695,6,0) ∨ k = (770,4722,5,0) ∨ k = (770,4722,6,0) ∨ k = (770,4722,7,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0770.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P770L4274S4O0.box = b := Option.some.inj (sourceP770L4274S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0008.rowP770L4274S4O0 p w inside
  · subst k
    have same : P770L4274S5O0.box = b := Option.some.inj (sourceP770L4274S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0008.rowP770L4274S5O0 p w inside
  · subst k
    have same : P770L4274S6O0.box = b := Option.some.inj (sourceP770L4274S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0008.rowP770L4274S6O0 p w inside
  · subst k
    have same : P770L4274S7O0.box = b := Option.some.inj (sourceP770L4274S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0008.rowP770L4274S7O0 p w inside
  · subst k
    have same : P770L4274S8O0.box = b := Option.some.inj (sourceP770L4274S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0008.rowP770L4274S8O0 p w inside
  · subst k
    have same : P770L4274S9O0.box = b := Option.some.inj (sourceP770L4274S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0008.rowP770L4274S9O0 p w inside
  · subst k
    have same : P770L4608S2O0.box = b := Option.some.inj (sourceP770L4608S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0008.rowP770L4608S2O0 p w inside
  · subst k
    have same : P770L4608S3O0.box = b := Option.some.inj (sourceP770L4608S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0008.rowP770L4608S3O0 p w inside
  · subst k
    have same : P770L4608S5O0.box = b := Option.some.inj (sourceP770L4608S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0008.rowP770L4608S5O0 p w inside
  · subst k
    have same : P770L4695S3O0.box = b := Option.some.inj (sourceP770L4695S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0008.rowP770L4695S3O0 p w inside
  · subst k
    have same : P770L4695S4O0.box = b := Option.some.inj (sourceP770L4695S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0008.rowP770L4695S4O0 p w inside
  · subst k
    have same : P770L4695S5O0.box = b := Option.some.inj (sourceP770L4695S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0008.rowP770L4695S5O0 p w inside
  · subst k
    have same : P770L4695S6O0.box = b := Option.some.inj (sourceP770L4695S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0008.rowP770L4695S6O0 p w inside
  · subst k
    have same : P770L4722S5O0.box = b := Option.some.inj (sourceP770L4722S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0008.rowP770L4722S5O0 p w inside
  · subst k
    have same : P770L4722S6O0.box = b := Option.some.inj (sourceP770L4722S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0008.rowP770L4722S6O0 p w inside
  · subst k
    have same : P770L4722S7O0.box = b := Option.some.inj (sourceP770L4722S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0008.rowP770L4722S7O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0770Block0008
