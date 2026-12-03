import Cloud.Route.Crop.AppliedLinksPart0770Block0004
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0770Block0004
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((770,1763,7,0),P770L1763S7O0.box),((770,1763,8,0),P770L1763S8O0.box),((770,2011,2,0),P770L2011S2O0.box),((770,2011,3,0),P770L2011S3O0.box),((770,2011,4,0),P770L2011S4O0.box),((770,2011,5,0),P770L2011S5O0.box),((770,2011,6,0),P770L2011S6O0.box),((770,2011,7,0),P770L2011S7O0.box),((770,2011,8,0),P770L2011S8O0.box),((770,2927,0,0),P770L2927S0O0.box),((770,2927,1,0),P770L2927S1O0.box),((770,3041,0,0),P770L3041S0O0.box),((770,3041,1,0),P770L3041S1O0.box),((770,3041,3,0),P770L3041S3O0.box),((770,3041,4,0),P770L3041S4O0.box),((770,3054,3,0),P770L3054S3O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP770L1763S7O0 : source (770,1763,7,0) = some P770L1763S7O0.box := by decide +kernel
theorem sourceP770L1763S8O0 : source (770,1763,8,0) = some P770L1763S8O0.box := by decide +kernel
theorem sourceP770L2011S2O0 : source (770,2011,2,0) = some P770L2011S2O0.box := by decide +kernel
theorem sourceP770L2011S3O0 : source (770,2011,3,0) = some P770L2011S3O0.box := by decide +kernel
theorem sourceP770L2011S4O0 : source (770,2011,4,0) = some P770L2011S4O0.box := by decide +kernel
theorem sourceP770L2011S5O0 : source (770,2011,5,0) = some P770L2011S5O0.box := by decide +kernel
theorem sourceP770L2011S6O0 : source (770,2011,6,0) = some P770L2011S6O0.box := by decide +kernel
theorem sourceP770L2011S7O0 : source (770,2011,7,0) = some P770L2011S7O0.box := by decide +kernel
theorem sourceP770L2011S8O0 : source (770,2011,8,0) = some P770L2011S8O0.box := by decide +kernel
theorem sourceP770L2927S0O0 : source (770,2927,0,0) = some P770L2927S0O0.box := by decide +kernel
theorem sourceP770L2927S1O0 : source (770,2927,1,0) = some P770L2927S1O0.box := by decide +kernel
theorem sourceP770L3041S0O0 : source (770,3041,0,0) = some P770L3041S0O0.box := by decide +kernel
theorem sourceP770L3041S1O0 : source (770,3041,1,0) = some P770L3041S1O0.box := by decide +kernel
theorem sourceP770L3041S3O0 : source (770,3041,3,0) = some P770L3041S3O0.box := by decide +kernel
theorem sourceP770L3041S4O0 : source (770,3041,4,0) = some P770L3041S4O0.box := by decide +kernel
theorem sourceP770L3054S3O0 : source (770,3054,3,0) = some P770L3054S3O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (770,1763,7,0) ∨ k = (770,1763,8,0) ∨ k = (770,2011,2,0) ∨ k = (770,2011,3,0) ∨ k = (770,2011,4,0) ∨ k = (770,2011,5,0) ∨ k = (770,2011,6,0) ∨ k = (770,2011,7,0) ∨ k = (770,2011,8,0) ∨ k = (770,2927,0,0) ∨ k = (770,2927,1,0) ∨ k = (770,3041,0,0) ∨ k = (770,3041,1,0) ∨ k = (770,3041,3,0) ∨ k = (770,3041,4,0) ∨ k = (770,3054,3,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0770.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P770L1763S7O0.box = b := Option.some.inj (sourceP770L1763S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0004.rowP770L1763S7O0 p w inside
  · subst k
    have same : P770L1763S8O0.box = b := Option.some.inj (sourceP770L1763S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0004.rowP770L1763S8O0 p w inside
  · subst k
    have same : P770L2011S2O0.box = b := Option.some.inj (sourceP770L2011S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0004.rowP770L2011S2O0 p w inside
  · subst k
    have same : P770L2011S3O0.box = b := Option.some.inj (sourceP770L2011S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0004.rowP770L2011S3O0 p w inside
  · subst k
    have same : P770L2011S4O0.box = b := Option.some.inj (sourceP770L2011S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0004.rowP770L2011S4O0 p w inside
  · subst k
    have same : P770L2011S5O0.box = b := Option.some.inj (sourceP770L2011S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0004.rowP770L2011S5O0 p w inside
  · subst k
    have same : P770L2011S6O0.box = b := Option.some.inj (sourceP770L2011S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0004.rowP770L2011S6O0 p w inside
  · subst k
    have same : P770L2011S7O0.box = b := Option.some.inj (sourceP770L2011S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0004.rowP770L2011S7O0 p w inside
  · subst k
    have same : P770L2011S8O0.box = b := Option.some.inj (sourceP770L2011S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0004.rowP770L2011S8O0 p w inside
  · subst k
    have same : P770L2927S0O0.box = b := Option.some.inj (sourceP770L2927S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0004.rowP770L2927S0O0 p w inside
  · subst k
    have same : P770L2927S1O0.box = b := Option.some.inj (sourceP770L2927S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0004.rowP770L2927S1O0 p w inside
  · subst k
    have same : P770L3041S0O0.box = b := Option.some.inj (sourceP770L3041S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0004.rowP770L3041S0O0 p w inside
  · subst k
    have same : P770L3041S1O0.box = b := Option.some.inj (sourceP770L3041S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0004.rowP770L3041S1O0 p w inside
  · subst k
    have same : P770L3041S3O0.box = b := Option.some.inj (sourceP770L3041S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0004.rowP770L3041S3O0 p w inside
  · subst k
    have same : P770L3041S4O0.box = b := Option.some.inj (sourceP770L3041S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0004.rowP770L3041S4O0 p w inside
  · subst k
    have same : P770L3054S3O0.box = b := Option.some.inj (sourceP770L3054S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0004.rowP770L3054S3O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0770Block0004
