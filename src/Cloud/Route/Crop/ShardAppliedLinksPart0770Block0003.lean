import Cloud.Route.Crop.AppliedLinksPart0770Block0003
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0770Block0003
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((770,1729,2,0),P770L1729S2O0.box),((770,1729,6,0),P770L1729S6O0.box),((770,1729,7,0),P770L1729S7O0.box),((770,1737,0,0),P770L1737S0O0.box),((770,1737,1,0),P770L1737S1O0.box),((770,1737,2,0),P770L1737S2O0.box),((770,1737,6,0),P770L1737S6O0.box),((770,1737,7,0),P770L1737S7O0.box),((770,1737,8,0),P770L1737S8O0.box),((770,1737,9,0),P770L1737S9O0.box),((770,1737,12,0),P770L1737S12O0.box),((770,1737,14,0),P770L1737S14O0.box),((770,1737,16,0),P770L1737S16O0.box),((770,1737,17,0),P770L1737S17O0.box),((770,1763,0,0),P770L1763S0O0.box),((770,1763,1,0),P770L1763S1O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP770L1729S2O0 : source (770,1729,2,0) = some P770L1729S2O0.box := by decide +kernel
theorem sourceP770L1729S6O0 : source (770,1729,6,0) = some P770L1729S6O0.box := by decide +kernel
theorem sourceP770L1729S7O0 : source (770,1729,7,0) = some P770L1729S7O0.box := by decide +kernel
theorem sourceP770L1737S0O0 : source (770,1737,0,0) = some P770L1737S0O0.box := by decide +kernel
theorem sourceP770L1737S1O0 : source (770,1737,1,0) = some P770L1737S1O0.box := by decide +kernel
theorem sourceP770L1737S2O0 : source (770,1737,2,0) = some P770L1737S2O0.box := by decide +kernel
theorem sourceP770L1737S6O0 : source (770,1737,6,0) = some P770L1737S6O0.box := by decide +kernel
theorem sourceP770L1737S7O0 : source (770,1737,7,0) = some P770L1737S7O0.box := by decide +kernel
theorem sourceP770L1737S8O0 : source (770,1737,8,0) = some P770L1737S8O0.box := by decide +kernel
theorem sourceP770L1737S9O0 : source (770,1737,9,0) = some P770L1737S9O0.box := by decide +kernel
theorem sourceP770L1737S12O0 : source (770,1737,12,0) = some P770L1737S12O0.box := by decide +kernel
theorem sourceP770L1737S14O0 : source (770,1737,14,0) = some P770L1737S14O0.box := by decide +kernel
theorem sourceP770L1737S16O0 : source (770,1737,16,0) = some P770L1737S16O0.box := by decide +kernel
theorem sourceP770L1737S17O0 : source (770,1737,17,0) = some P770L1737S17O0.box := by decide +kernel
theorem sourceP770L1763S0O0 : source (770,1763,0,0) = some P770L1763S0O0.box := by decide +kernel
theorem sourceP770L1763S1O0 : source (770,1763,1,0) = some P770L1763S1O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (770,1729,2,0) ∨ k = (770,1729,6,0) ∨ k = (770,1729,7,0) ∨ k = (770,1737,0,0) ∨ k = (770,1737,1,0) ∨ k = (770,1737,2,0) ∨ k = (770,1737,6,0) ∨ k = (770,1737,7,0) ∨ k = (770,1737,8,0) ∨ k = (770,1737,9,0) ∨ k = (770,1737,12,0) ∨ k = (770,1737,14,0) ∨ k = (770,1737,16,0) ∨ k = (770,1737,17,0) ∨ k = (770,1763,0,0) ∨ k = (770,1763,1,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0770.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P770L1729S2O0.box = b := Option.some.inj (sourceP770L1729S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0003.rowP770L1729S2O0 p w inside
  · subst k
    have same : P770L1729S6O0.box = b := Option.some.inj (sourceP770L1729S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0003.rowP770L1729S6O0 p w inside
  · subst k
    have same : P770L1729S7O0.box = b := Option.some.inj (sourceP770L1729S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0003.rowP770L1729S7O0 p w inside
  · subst k
    have same : P770L1737S0O0.box = b := Option.some.inj (sourceP770L1737S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0003.rowP770L1737S0O0 p w inside
  · subst k
    have same : P770L1737S1O0.box = b := Option.some.inj (sourceP770L1737S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0003.rowP770L1737S1O0 p w inside
  · subst k
    have same : P770L1737S2O0.box = b := Option.some.inj (sourceP770L1737S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0003.rowP770L1737S2O0 p w inside
  · subst k
    have same : P770L1737S6O0.box = b := Option.some.inj (sourceP770L1737S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0003.rowP770L1737S6O0 p w inside
  · subst k
    have same : P770L1737S7O0.box = b := Option.some.inj (sourceP770L1737S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0003.rowP770L1737S7O0 p w inside
  · subst k
    have same : P770L1737S8O0.box = b := Option.some.inj (sourceP770L1737S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0003.rowP770L1737S8O0 p w inside
  · subst k
    have same : P770L1737S9O0.box = b := Option.some.inj (sourceP770L1737S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0003.rowP770L1737S9O0 p w inside
  · subst k
    have same : P770L1737S12O0.box = b := Option.some.inj (sourceP770L1737S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0003.rowP770L1737S12O0 p w inside
  · subst k
    have same : P770L1737S14O0.box = b := Option.some.inj (sourceP770L1737S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0003.rowP770L1737S14O0 p w inside
  · subst k
    have same : P770L1737S16O0.box = b := Option.some.inj (sourceP770L1737S16O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0003.rowP770L1737S16O0 p w inside
  · subst k
    have same : P770L1737S17O0.box = b := Option.some.inj (sourceP770L1737S17O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0003.rowP770L1737S17O0 p w inside
  · subst k
    have same : P770L1763S0O0.box = b := Option.some.inj (sourceP770L1763S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0003.rowP770L1763S0O0 p w inside
  · subst k
    have same : P770L1763S1O0.box = b := Option.some.inj (sourceP770L1763S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0003.rowP770L1763S1O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0770Block0003
