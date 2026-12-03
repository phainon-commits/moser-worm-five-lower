import Cloud.Route.Crop.AppliedLinksPart0770Block0006
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0770Block0006
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((770,3085,9,0),P770L3085S9O0.box),((770,3085,10,0),P770L3085S10O0.box),((770,3085,14,0),P770L3085S14O0.box),((770,3097,0,0),P770L3097S0O0.box),((770,3097,1,0),P770L3097S1O0.box),((770,3097,2,0),P770L3097S2O0.box),((770,3097,3,0),P770L3097S3O0.box),((770,3102,2,0),P770L3102S2O0.box),((770,3102,3,0),P770L3102S3O0.box),((770,3102,4,0),P770L3102S4O0.box),((770,3112,0,0),P770L3112S0O0.box),((770,3112,1,0),P770L3112S1O0.box),((770,3112,2,0),P770L3112S2O0.box),((770,3112,6,0),P770L3112S6O0.box),((770,3112,13,0),P770L3112S13O0.box),((770,3136,0,0),P770L3136S0O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP770L3085S9O0 : source (770,3085,9,0) = some P770L3085S9O0.box := by decide +kernel
theorem sourceP770L3085S10O0 : source (770,3085,10,0) = some P770L3085S10O0.box := by decide +kernel
theorem sourceP770L3085S14O0 : source (770,3085,14,0) = some P770L3085S14O0.box := by decide +kernel
theorem sourceP770L3097S0O0 : source (770,3097,0,0) = some P770L3097S0O0.box := by decide +kernel
theorem sourceP770L3097S1O0 : source (770,3097,1,0) = some P770L3097S1O0.box := by decide +kernel
theorem sourceP770L3097S2O0 : source (770,3097,2,0) = some P770L3097S2O0.box := by decide +kernel
theorem sourceP770L3097S3O0 : source (770,3097,3,0) = some P770L3097S3O0.box := by decide +kernel
theorem sourceP770L3102S2O0 : source (770,3102,2,0) = some P770L3102S2O0.box := by decide +kernel
theorem sourceP770L3102S3O0 : source (770,3102,3,0) = some P770L3102S3O0.box := by decide +kernel
theorem sourceP770L3102S4O0 : source (770,3102,4,0) = some P770L3102S4O0.box := by decide +kernel
theorem sourceP770L3112S0O0 : source (770,3112,0,0) = some P770L3112S0O0.box := by decide +kernel
theorem sourceP770L3112S1O0 : source (770,3112,1,0) = some P770L3112S1O0.box := by decide +kernel
theorem sourceP770L3112S2O0 : source (770,3112,2,0) = some P770L3112S2O0.box := by decide +kernel
theorem sourceP770L3112S6O0 : source (770,3112,6,0) = some P770L3112S6O0.box := by decide +kernel
theorem sourceP770L3112S13O0 : source (770,3112,13,0) = some P770L3112S13O0.box := by decide +kernel
theorem sourceP770L3136S0O0 : source (770,3136,0,0) = some P770L3136S0O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (770,3085,9,0) ∨ k = (770,3085,10,0) ∨ k = (770,3085,14,0) ∨ k = (770,3097,0,0) ∨ k = (770,3097,1,0) ∨ k = (770,3097,2,0) ∨ k = (770,3097,3,0) ∨ k = (770,3102,2,0) ∨ k = (770,3102,3,0) ∨ k = (770,3102,4,0) ∨ k = (770,3112,0,0) ∨ k = (770,3112,1,0) ∨ k = (770,3112,2,0) ∨ k = (770,3112,6,0) ∨ k = (770,3112,13,0) ∨ k = (770,3136,0,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0770.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P770L3085S9O0.box = b := Option.some.inj (sourceP770L3085S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0006.rowP770L3085S9O0 p w inside
  · subst k
    have same : P770L3085S10O0.box = b := Option.some.inj (sourceP770L3085S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0006.rowP770L3085S10O0 p w inside
  · subst k
    have same : P770L3085S14O0.box = b := Option.some.inj (sourceP770L3085S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0006.rowP770L3085S14O0 p w inside
  · subst k
    have same : P770L3097S0O0.box = b := Option.some.inj (sourceP770L3097S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0006.rowP770L3097S0O0 p w inside
  · subst k
    have same : P770L3097S1O0.box = b := Option.some.inj (sourceP770L3097S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0006.rowP770L3097S1O0 p w inside
  · subst k
    have same : P770L3097S2O0.box = b := Option.some.inj (sourceP770L3097S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0006.rowP770L3097S2O0 p w inside
  · subst k
    have same : P770L3097S3O0.box = b := Option.some.inj (sourceP770L3097S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0006.rowP770L3097S3O0 p w inside
  · subst k
    have same : P770L3102S2O0.box = b := Option.some.inj (sourceP770L3102S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0006.rowP770L3102S2O0 p w inside
  · subst k
    have same : P770L3102S3O0.box = b := Option.some.inj (sourceP770L3102S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0006.rowP770L3102S3O0 p w inside
  · subst k
    have same : P770L3102S4O0.box = b := Option.some.inj (sourceP770L3102S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0006.rowP770L3102S4O0 p w inside
  · subst k
    have same : P770L3112S0O0.box = b := Option.some.inj (sourceP770L3112S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0006.rowP770L3112S0O0 p w inside
  · subst k
    have same : P770L3112S1O0.box = b := Option.some.inj (sourceP770L3112S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0006.rowP770L3112S1O0 p w inside
  · subst k
    have same : P770L3112S2O0.box = b := Option.some.inj (sourceP770L3112S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0006.rowP770L3112S2O0 p w inside
  · subst k
    have same : P770L3112S6O0.box = b := Option.some.inj (sourceP770L3112S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0006.rowP770L3112S6O0 p w inside
  · subst k
    have same : P770L3112S13O0.box = b := Option.some.inj (sourceP770L3112S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0006.rowP770L3112S13O0 p w inside
  · subst k
    have same : P770L3136S0O0.box = b := Option.some.inj (sourceP770L3136S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0006.rowP770L3136S0O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0770Block0006
