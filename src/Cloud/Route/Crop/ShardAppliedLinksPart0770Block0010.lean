import Cloud.Route.Crop.AppliedLinksPart0770Block0010
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0770Block0010
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((770,4823,6,0),P770L4823S6O0.box),((770,4823,7,0),P770L4823S7O0.box),((770,4843,4,0),P770L4843S4O0.box),((770,4843,6,0),P770L4843S6O0.box),((770,4843,7,0),P770L4843S7O0.box),((770,4843,8,0),P770L4843S8O0.box),((770,4843,9,0),P770L4843S9O0.box),((770,4843,10,0),P770L4843S10O0.box),((770,4854,0,0),P770L4854S0O0.box),((770,4854,1,0),P770L4854S1O0.box),((770,4854,2,0),P770L4854S2O0.box),((770,4854,3,0),P770L4854S3O0.box),((770,4854,4,0),P770L4854S4O0.box),((770,4872,0,0),P770L4872S0O0.box),((770,4872,1,0),P770L4872S1O0.box),((770,4872,2,0),P770L4872S2O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP770L4823S6O0 : source (770,4823,6,0) = some P770L4823S6O0.box := by decide +kernel
theorem sourceP770L4823S7O0 : source (770,4823,7,0) = some P770L4823S7O0.box := by decide +kernel
theorem sourceP770L4843S4O0 : source (770,4843,4,0) = some P770L4843S4O0.box := by decide +kernel
theorem sourceP770L4843S6O0 : source (770,4843,6,0) = some P770L4843S6O0.box := by decide +kernel
theorem sourceP770L4843S7O0 : source (770,4843,7,0) = some P770L4843S7O0.box := by decide +kernel
theorem sourceP770L4843S8O0 : source (770,4843,8,0) = some P770L4843S8O0.box := by decide +kernel
theorem sourceP770L4843S9O0 : source (770,4843,9,0) = some P770L4843S9O0.box := by decide +kernel
theorem sourceP770L4843S10O0 : source (770,4843,10,0) = some P770L4843S10O0.box := by decide +kernel
theorem sourceP770L4854S0O0 : source (770,4854,0,0) = some P770L4854S0O0.box := by decide +kernel
theorem sourceP770L4854S1O0 : source (770,4854,1,0) = some P770L4854S1O0.box := by decide +kernel
theorem sourceP770L4854S2O0 : source (770,4854,2,0) = some P770L4854S2O0.box := by decide +kernel
theorem sourceP770L4854S3O0 : source (770,4854,3,0) = some P770L4854S3O0.box := by decide +kernel
theorem sourceP770L4854S4O0 : source (770,4854,4,0) = some P770L4854S4O0.box := by decide +kernel
theorem sourceP770L4872S0O0 : source (770,4872,0,0) = some P770L4872S0O0.box := by decide +kernel
theorem sourceP770L4872S1O0 : source (770,4872,1,0) = some P770L4872S1O0.box := by decide +kernel
theorem sourceP770L4872S2O0 : source (770,4872,2,0) = some P770L4872S2O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (770,4823,6,0) ∨ k = (770,4823,7,0) ∨ k = (770,4843,4,0) ∨ k = (770,4843,6,0) ∨ k = (770,4843,7,0) ∨ k = (770,4843,8,0) ∨ k = (770,4843,9,0) ∨ k = (770,4843,10,0) ∨ k = (770,4854,0,0) ∨ k = (770,4854,1,0) ∨ k = (770,4854,2,0) ∨ k = (770,4854,3,0) ∨ k = (770,4854,4,0) ∨ k = (770,4872,0,0) ∨ k = (770,4872,1,0) ∨ k = (770,4872,2,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0770.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P770L4823S6O0.box = b := Option.some.inj (sourceP770L4823S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0010.rowP770L4823S6O0 p w inside
  · subst k
    have same : P770L4823S7O0.box = b := Option.some.inj (sourceP770L4823S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0010.rowP770L4823S7O0 p w inside
  · subst k
    have same : P770L4843S4O0.box = b := Option.some.inj (sourceP770L4843S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0010.rowP770L4843S4O0 p w inside
  · subst k
    have same : P770L4843S6O0.box = b := Option.some.inj (sourceP770L4843S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0010.rowP770L4843S6O0 p w inside
  · subst k
    have same : P770L4843S7O0.box = b := Option.some.inj (sourceP770L4843S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0010.rowP770L4843S7O0 p w inside
  · subst k
    have same : P770L4843S8O0.box = b := Option.some.inj (sourceP770L4843S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0010.rowP770L4843S8O0 p w inside
  · subst k
    have same : P770L4843S9O0.box = b := Option.some.inj (sourceP770L4843S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0010.rowP770L4843S9O0 p w inside
  · subst k
    have same : P770L4843S10O0.box = b := Option.some.inj (sourceP770L4843S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0010.rowP770L4843S10O0 p w inside
  · subst k
    have same : P770L4854S0O0.box = b := Option.some.inj (sourceP770L4854S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0010.rowP770L4854S0O0 p w inside
  · subst k
    have same : P770L4854S1O0.box = b := Option.some.inj (sourceP770L4854S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0010.rowP770L4854S1O0 p w inside
  · subst k
    have same : P770L4854S2O0.box = b := Option.some.inj (sourceP770L4854S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0010.rowP770L4854S2O0 p w inside
  · subst k
    have same : P770L4854S3O0.box = b := Option.some.inj (sourceP770L4854S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0010.rowP770L4854S3O0 p w inside
  · subst k
    have same : P770L4854S4O0.box = b := Option.some.inj (sourceP770L4854S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0010.rowP770L4854S4O0 p w inside
  · subst k
    have same : P770L4872S0O0.box = b := Option.some.inj (sourceP770L4872S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0010.rowP770L4872S0O0 p w inside
  · subst k
    have same : P770L4872S1O0.box = b := Option.some.inj (sourceP770L4872S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0010.rowP770L4872S1O0 p w inside
  · subst k
    have same : P770L4872S2O0.box = b := Option.some.inj (sourceP770L4872S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0770Block0010.rowP770L4872S2O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0770Block0010
