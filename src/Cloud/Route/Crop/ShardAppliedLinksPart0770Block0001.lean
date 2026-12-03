import Cloud.Route.Crop.AppliedLinksPart0770Block0001
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0770Block0001
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((770,859,1,0),P770L859S1O0.box),((770,859,2,0),P770L859S2O0.box),((770,859,3,0),P770L859S3O0.box),((770,859,4,0),P770L859S4O0.box),((770,859,5,0),P770L859S5O0.box),((770,859,6,0),P770L859S6O0.box),((770,859,7,0),P770L859S7O0.box),((770,892,0,0),P770L892S0O0.box),((770,990,1,0),P770L990S1O0.box),((770,990,2,0),P770L990S2O0.box),((770,990,3,0),P770L990S3O0.box),((770,990,4,0),P770L990S4O0.box),((770,990,5,0),P770L990S5O0.box),((770,990,6,0),P770L990S6O0.box),((770,990,7,0),P770L990S7O0.box),((770,990,8,0),P770L990S8O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP770L859S1O0 : source (770,859,1,0) = some P770L859S1O0.box := by decide +kernel
theorem sourceP770L859S2O0 : source (770,859,2,0) = some P770L859S2O0.box := by decide +kernel
theorem sourceP770L859S3O0 : source (770,859,3,0) = some P770L859S3O0.box := by decide +kernel
theorem sourceP770L859S4O0 : source (770,859,4,0) = some P770L859S4O0.box := by decide +kernel
theorem sourceP770L859S5O0 : source (770,859,5,0) = some P770L859S5O0.box := by decide +kernel
theorem sourceP770L859S6O0 : source (770,859,6,0) = some P770L859S6O0.box := by decide +kernel
theorem sourceP770L859S7O0 : source (770,859,7,0) = some P770L859S7O0.box := by decide +kernel
theorem sourceP770L892S0O0 : source (770,892,0,0) = some P770L892S0O0.box := by decide +kernel
theorem sourceP770L990S1O0 : source (770,990,1,0) = some P770L990S1O0.box := by decide +kernel
theorem sourceP770L990S2O0 : source (770,990,2,0) = some P770L990S2O0.box := by decide +kernel
theorem sourceP770L990S3O0 : source (770,990,3,0) = some P770L990S3O0.box := by decide +kernel
theorem sourceP770L990S4O0 : source (770,990,4,0) = some P770L990S4O0.box := by decide +kernel
theorem sourceP770L990S5O0 : source (770,990,5,0) = some P770L990S5O0.box := by decide +kernel
theorem sourceP770L990S6O0 : source (770,990,6,0) = some P770L990S6O0.box := by decide +kernel
theorem sourceP770L990S7O0 : source (770,990,7,0) = some P770L990S7O0.box := by decide +kernel
theorem sourceP770L990S8O0 : source (770,990,8,0) = some P770L990S8O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (770,859,1,0) ∨ k = (770,859,2,0) ∨ k = (770,859,3,0) ∨ k = (770,859,4,0) ∨ k = (770,859,5,0) ∨ k = (770,859,6,0) ∨ k = (770,859,7,0) ∨ k = (770,892,0,0) ∨ k = (770,990,1,0) ∨ k = (770,990,2,0) ∨ k = (770,990,3,0) ∨ k = (770,990,4,0) ∨ k = (770,990,5,0) ∨ k = (770,990,6,0) ∨ k = (770,990,7,0) ∨ k = (770,990,8,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0770.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P770L859S1O0.box = b := Option.some.inj (sourceP770L859S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0001.rowP770L859S1O0 p w inside
  · subst k
    have same : P770L859S2O0.box = b := Option.some.inj (sourceP770L859S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0001.rowP770L859S2O0 p w inside
  · subst k
    have same : P770L859S3O0.box = b := Option.some.inj (sourceP770L859S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0001.rowP770L859S3O0 p w inside
  · subst k
    have same : P770L859S4O0.box = b := Option.some.inj (sourceP770L859S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0001.rowP770L859S4O0 p w inside
  · subst k
    have same : P770L859S5O0.box = b := Option.some.inj (sourceP770L859S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0001.rowP770L859S5O0 p w inside
  · subst k
    have same : P770L859S6O0.box = b := Option.some.inj (sourceP770L859S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0001.rowP770L859S6O0 p w inside
  · subst k
    have same : P770L859S7O0.box = b := Option.some.inj (sourceP770L859S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0001.rowP770L859S7O0 p w inside
  · subst k
    have same : P770L892S0O0.box = b := Option.some.inj (sourceP770L892S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0001.rowP770L892S0O0 p w inside
  · subst k
    have same : P770L990S1O0.box = b := Option.some.inj (sourceP770L990S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0001.rowP770L990S1O0 p w inside
  · subst k
    have same : P770L990S2O0.box = b := Option.some.inj (sourceP770L990S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0001.rowP770L990S2O0 p w inside
  · subst k
    have same : P770L990S3O0.box = b := Option.some.inj (sourceP770L990S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0001.rowP770L990S3O0 p w inside
  · subst k
    have same : P770L990S4O0.box = b := Option.some.inj (sourceP770L990S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0001.rowP770L990S4O0 p w inside
  · subst k
    have same : P770L990S5O0.box = b := Option.some.inj (sourceP770L990S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0001.rowP770L990S5O0 p w inside
  · subst k
    have same : P770L990S6O0.box = b := Option.some.inj (sourceP770L990S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0001.rowP770L990S6O0 p w inside
  · subst k
    have same : P770L990S7O0.box = b := Option.some.inj (sourceP770L990S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0001.rowP770L990S7O0 p w inside
  · subst k
    have same : P770L990S8O0.box = b := Option.some.inj (sourceP770L990S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0001.rowP770L990S8O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0770Block0001
