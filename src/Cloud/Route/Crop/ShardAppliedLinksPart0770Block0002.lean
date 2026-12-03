import Cloud.Route.Crop.AppliedLinksPart0770Block0002
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0770Block0002
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((770,990,9,0),P770L990S9O0.box),((770,990,10,0),P770L990S10O0.box),((770,992,0,0),P770L992S0O0.box),((770,992,1,0),P770L992S1O0.box),((770,992,2,0),P770L992S2O0.box),((770,992,3,0),P770L992S3O0.box),((770,992,4,0),P770L992S4O0.box),((770,992,5,0),P770L992S5O0.box),((770,992,6,0),P770L992S6O0.box),((770,1167,0,0),P770L1167S0O0.box),((770,1167,1,0),P770L1167S1O0.box),((770,1167,2,0),P770L1167S2O0.box),((770,1274,3,0),P770L1274S3O0.box),((770,1274,6,0),P770L1274S6O0.box),((770,1729,0,0),P770L1729S0O0.box),((770,1729,1,0),P770L1729S1O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP770L990S9O0 : source (770,990,9,0) = some P770L990S9O0.box := by decide +kernel
theorem sourceP770L990S10O0 : source (770,990,10,0) = some P770L990S10O0.box := by decide +kernel
theorem sourceP770L992S0O0 : source (770,992,0,0) = some P770L992S0O0.box := by decide +kernel
theorem sourceP770L992S1O0 : source (770,992,1,0) = some P770L992S1O0.box := by decide +kernel
theorem sourceP770L992S2O0 : source (770,992,2,0) = some P770L992S2O0.box := by decide +kernel
theorem sourceP770L992S3O0 : source (770,992,3,0) = some P770L992S3O0.box := by decide +kernel
theorem sourceP770L992S4O0 : source (770,992,4,0) = some P770L992S4O0.box := by decide +kernel
theorem sourceP770L992S5O0 : source (770,992,5,0) = some P770L992S5O0.box := by decide +kernel
theorem sourceP770L992S6O0 : source (770,992,6,0) = some P770L992S6O0.box := by decide +kernel
theorem sourceP770L1167S0O0 : source (770,1167,0,0) = some P770L1167S0O0.box := by decide +kernel
theorem sourceP770L1167S1O0 : source (770,1167,1,0) = some P770L1167S1O0.box := by decide +kernel
theorem sourceP770L1167S2O0 : source (770,1167,2,0) = some P770L1167S2O0.box := by decide +kernel
theorem sourceP770L1274S3O0 : source (770,1274,3,0) = some P770L1274S3O0.box := by decide +kernel
theorem sourceP770L1274S6O0 : source (770,1274,6,0) = some P770L1274S6O0.box := by decide +kernel
theorem sourceP770L1729S0O0 : source (770,1729,0,0) = some P770L1729S0O0.box := by decide +kernel
theorem sourceP770L1729S1O0 : source (770,1729,1,0) = some P770L1729S1O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (770,990,9,0) ∨ k = (770,990,10,0) ∨ k = (770,992,0,0) ∨ k = (770,992,1,0) ∨ k = (770,992,2,0) ∨ k = (770,992,3,0) ∨ k = (770,992,4,0) ∨ k = (770,992,5,0) ∨ k = (770,992,6,0) ∨ k = (770,1167,0,0) ∨ k = (770,1167,1,0) ∨ k = (770,1167,2,0) ∨ k = (770,1274,3,0) ∨ k = (770,1274,6,0) ∨ k = (770,1729,0,0) ∨ k = (770,1729,1,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0770.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P770L990S9O0.box = b := Option.some.inj (sourceP770L990S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0002.rowP770L990S9O0 p w inside
  · subst k
    have same : P770L990S10O0.box = b := Option.some.inj (sourceP770L990S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0002.rowP770L990S10O0 p w inside
  · subst k
    have same : P770L992S0O0.box = b := Option.some.inj (sourceP770L992S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0002.rowP770L992S0O0 p w inside
  · subst k
    have same : P770L992S1O0.box = b := Option.some.inj (sourceP770L992S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0002.rowP770L992S1O0 p w inside
  · subst k
    have same : P770L992S2O0.box = b := Option.some.inj (sourceP770L992S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0002.rowP770L992S2O0 p w inside
  · subst k
    have same : P770L992S3O0.box = b := Option.some.inj (sourceP770L992S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0002.rowP770L992S3O0 p w inside
  · subst k
    have same : P770L992S4O0.box = b := Option.some.inj (sourceP770L992S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0002.rowP770L992S4O0 p w inside
  · subst k
    have same : P770L992S5O0.box = b := Option.some.inj (sourceP770L992S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0002.rowP770L992S5O0 p w inside
  · subst k
    have same : P770L992S6O0.box = b := Option.some.inj (sourceP770L992S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0002.rowP770L992S6O0 p w inside
  · subst k
    have same : P770L1167S0O0.box = b := Option.some.inj (sourceP770L1167S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0002.rowP770L1167S0O0 p w inside
  · subst k
    have same : P770L1167S1O0.box = b := Option.some.inj (sourceP770L1167S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0002.rowP770L1167S1O0 p w inside
  · subst k
    have same : P770L1167S2O0.box = b := Option.some.inj (sourceP770L1167S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0002.rowP770L1167S2O0 p w inside
  · subst k
    have same : P770L1274S3O0.box = b := Option.some.inj (sourceP770L1274S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0002.rowP770L1274S3O0 p w inside
  · subst k
    have same : P770L1274S6O0.box = b := Option.some.inj (sourceP770L1274S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0002.rowP770L1274S6O0 p w inside
  · subst k
    have same : P770L1729S0O0.box = b := Option.some.inj (sourceP770L1729S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0002.rowP770L1729S0O0 p w inside
  · subst k
    have same : P770L1729S1O0.box = b := Option.some.inj (sourceP770L1729S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0002.rowP770L1729S1O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0770Block0002
