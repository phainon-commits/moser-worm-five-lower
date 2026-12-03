import Cloud.Route.Crop.AppliedLinksPart0880Block0025
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0880Block0025
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((880,12692,20,0),P880L12692S20O0.box),((880,12692,21,0),P880L12692S21O0.box),((880,12692,22,0),P880L12692S22O0.box),((880,12692,23,0),P880L12692S23O0.box),((880,12692,24,0),P880L12692S24O0.box),((880,12692,25,0),P880L12692S25O0.box),((880,12693,4,0),P880L12693S4O0.box),((880,12693,5,0),P880L12693S5O0.box),((880,12693,6,0),P880L12693S6O0.box),((880,12694,9,0),P880L12694S9O0.box),((880,12694,11,0),P880L12694S11O0.box),((880,12695,4,0),P880L12695S4O0.box),((880,12695,6,0),P880L12695S6O0.box),((880,12695,9,0),P880L12695S9O0.box),((880,12695,11,0),P880L12695S11O0.box),((880,12696,7,0),P880L12696S7O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP880L12692S20O0 : source (880,12692,20,0) = some P880L12692S20O0.box := by decide +kernel
theorem sourceP880L12692S21O0 : source (880,12692,21,0) = some P880L12692S21O0.box := by decide +kernel
theorem sourceP880L12692S22O0 : source (880,12692,22,0) = some P880L12692S22O0.box := by decide +kernel
theorem sourceP880L12692S23O0 : source (880,12692,23,0) = some P880L12692S23O0.box := by decide +kernel
theorem sourceP880L12692S24O0 : source (880,12692,24,0) = some P880L12692S24O0.box := by decide +kernel
theorem sourceP880L12692S25O0 : source (880,12692,25,0) = some P880L12692S25O0.box := by decide +kernel
theorem sourceP880L12693S4O0 : source (880,12693,4,0) = some P880L12693S4O0.box := by decide +kernel
theorem sourceP880L12693S5O0 : source (880,12693,5,0) = some P880L12693S5O0.box := by decide +kernel
theorem sourceP880L12693S6O0 : source (880,12693,6,0) = some P880L12693S6O0.box := by decide +kernel
theorem sourceP880L12694S9O0 : source (880,12694,9,0) = some P880L12694S9O0.box := by decide +kernel
theorem sourceP880L12694S11O0 : source (880,12694,11,0) = some P880L12694S11O0.box := by decide +kernel
theorem sourceP880L12695S4O0 : source (880,12695,4,0) = some P880L12695S4O0.box := by decide +kernel
theorem sourceP880L12695S6O0 : source (880,12695,6,0) = some P880L12695S6O0.box := by decide +kernel
theorem sourceP880L12695S9O0 : source (880,12695,9,0) = some P880L12695S9O0.box := by decide +kernel
theorem sourceP880L12695S11O0 : source (880,12695,11,0) = some P880L12695S11O0.box := by decide +kernel
theorem sourceP880L12696S7O0 : source (880,12696,7,0) = some P880L12696S7O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (880,12692,20,0) ∨ k = (880,12692,21,0) ∨ k = (880,12692,22,0) ∨ k = (880,12692,23,0) ∨ k = (880,12692,24,0) ∨ k = (880,12692,25,0) ∨ k = (880,12693,4,0) ∨ k = (880,12693,5,0) ∨ k = (880,12693,6,0) ∨ k = (880,12694,9,0) ∨ k = (880,12694,11,0) ∨ k = (880,12695,4,0) ∨ k = (880,12695,6,0) ∨ k = (880,12695,9,0) ∨ k = (880,12695,11,0) ∨ k = (880,12696,7,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0880.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P880L12692S20O0.box = b := Option.some.inj (sourceP880L12692S20O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0025.rowP880L12692S20O0 p w inside
  · subst k
    have same : P880L12692S21O0.box = b := Option.some.inj (sourceP880L12692S21O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0025.rowP880L12692S21O0 p w inside
  · subst k
    have same : P880L12692S22O0.box = b := Option.some.inj (sourceP880L12692S22O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0025.rowP880L12692S22O0 p w inside
  · subst k
    have same : P880L12692S23O0.box = b := Option.some.inj (sourceP880L12692S23O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0025.rowP880L12692S23O0 p w inside
  · subst k
    have same : P880L12692S24O0.box = b := Option.some.inj (sourceP880L12692S24O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0025.rowP880L12692S24O0 p w inside
  · subst k
    have same : P880L12692S25O0.box = b := Option.some.inj (sourceP880L12692S25O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0025.rowP880L12692S25O0 p w inside
  · subst k
    have same : P880L12693S4O0.box = b := Option.some.inj (sourceP880L12693S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0025.rowP880L12693S4O0 p w inside
  · subst k
    have same : P880L12693S5O0.box = b := Option.some.inj (sourceP880L12693S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0025.rowP880L12693S5O0 p w inside
  · subst k
    have same : P880L12693S6O0.box = b := Option.some.inj (sourceP880L12693S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0025.rowP880L12693S6O0 p w inside
  · subst k
    have same : P880L12694S9O0.box = b := Option.some.inj (sourceP880L12694S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0025.rowP880L12694S9O0 p w inside
  · subst k
    have same : P880L12694S11O0.box = b := Option.some.inj (sourceP880L12694S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0025.rowP880L12694S11O0 p w inside
  · subst k
    have same : P880L12695S4O0.box = b := Option.some.inj (sourceP880L12695S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0025.rowP880L12695S4O0 p w inside
  · subst k
    have same : P880L12695S6O0.box = b := Option.some.inj (sourceP880L12695S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0025.rowP880L12695S6O0 p w inside
  · subst k
    have same : P880L12695S9O0.box = b := Option.some.inj (sourceP880L12695S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0025.rowP880L12695S9O0 p w inside
  · subst k
    have same : P880L12695S11O0.box = b := Option.some.inj (sourceP880L12695S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0025.rowP880L12695S11O0 p w inside
  · subst k
    have same : P880L12696S7O0.box = b := Option.some.inj (sourceP880L12696S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0025.rowP880L12696S7O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0880Block0025
