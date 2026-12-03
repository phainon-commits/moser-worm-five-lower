import Cloud.Route.Crop.AppliedLinksPart0880Block0023
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0880Block0023
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((880,12680,34,0),P880L12680S34O0.box),((880,12680,45,0),P880L12680S45O0.box),((880,12680,46,0),P880L12680S46O0.box),((880,12680,47,0),P880L12680S47O0.box),((880,12680,48,0),P880L12680S48O0.box),((880,12681,20,0),P880L12681S20O0.box),((880,12682,16,0),P880L12682S16O0.box),((880,12682,18,0),P880L12682S18O0.box),((880,12682,19,0),P880L12682S19O0.box),((880,12682,21,0),P880L12682S21O0.box),((880,12683,2,0),P880L12683S2O0.box),((880,12683,7,0),P880L12683S7O0.box),((880,12683,8,0),P880L12683S8O0.box),((880,12686,9,0),P880L12686S9O0.box),((880,12686,10,0),P880L12686S10O0.box),((880,12686,11,0),P880L12686S11O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP880L12680S34O0 : source (880,12680,34,0) = some P880L12680S34O0.box := by decide +kernel
theorem sourceP880L12680S45O0 : source (880,12680,45,0) = some P880L12680S45O0.box := by decide +kernel
theorem sourceP880L12680S46O0 : source (880,12680,46,0) = some P880L12680S46O0.box := by decide +kernel
theorem sourceP880L12680S47O0 : source (880,12680,47,0) = some P880L12680S47O0.box := by decide +kernel
theorem sourceP880L12680S48O0 : source (880,12680,48,0) = some P880L12680S48O0.box := by decide +kernel
theorem sourceP880L12681S20O0 : source (880,12681,20,0) = some P880L12681S20O0.box := by decide +kernel
theorem sourceP880L12682S16O0 : source (880,12682,16,0) = some P880L12682S16O0.box := by decide +kernel
theorem sourceP880L12682S18O0 : source (880,12682,18,0) = some P880L12682S18O0.box := by decide +kernel
theorem sourceP880L12682S19O0 : source (880,12682,19,0) = some P880L12682S19O0.box := by decide +kernel
theorem sourceP880L12682S21O0 : source (880,12682,21,0) = some P880L12682S21O0.box := by decide +kernel
theorem sourceP880L12683S2O0 : source (880,12683,2,0) = some P880L12683S2O0.box := by decide +kernel
theorem sourceP880L12683S7O0 : source (880,12683,7,0) = some P880L12683S7O0.box := by decide +kernel
theorem sourceP880L12683S8O0 : source (880,12683,8,0) = some P880L12683S8O0.box := by decide +kernel
theorem sourceP880L12686S9O0 : source (880,12686,9,0) = some P880L12686S9O0.box := by decide +kernel
theorem sourceP880L12686S10O0 : source (880,12686,10,0) = some P880L12686S10O0.box := by decide +kernel
theorem sourceP880L12686S11O0 : source (880,12686,11,0) = some P880L12686S11O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (880,12680,34,0) ∨ k = (880,12680,45,0) ∨ k = (880,12680,46,0) ∨ k = (880,12680,47,0) ∨ k = (880,12680,48,0) ∨ k = (880,12681,20,0) ∨ k = (880,12682,16,0) ∨ k = (880,12682,18,0) ∨ k = (880,12682,19,0) ∨ k = (880,12682,21,0) ∨ k = (880,12683,2,0) ∨ k = (880,12683,7,0) ∨ k = (880,12683,8,0) ∨ k = (880,12686,9,0) ∨ k = (880,12686,10,0) ∨ k = (880,12686,11,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0880.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P880L12680S34O0.box = b := Option.some.inj (sourceP880L12680S34O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0023.rowP880L12680S34O0 p w inside
  · subst k
    have same : P880L12680S45O0.box = b := Option.some.inj (sourceP880L12680S45O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0023.rowP880L12680S45O0 p w inside
  · subst k
    have same : P880L12680S46O0.box = b := Option.some.inj (sourceP880L12680S46O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0023.rowP880L12680S46O0 p w inside
  · subst k
    have same : P880L12680S47O0.box = b := Option.some.inj (sourceP880L12680S47O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0023.rowP880L12680S47O0 p w inside
  · subst k
    have same : P880L12680S48O0.box = b := Option.some.inj (sourceP880L12680S48O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0023.rowP880L12680S48O0 p w inside
  · subst k
    have same : P880L12681S20O0.box = b := Option.some.inj (sourceP880L12681S20O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0023.rowP880L12681S20O0 p w inside
  · subst k
    have same : P880L12682S16O0.box = b := Option.some.inj (sourceP880L12682S16O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0023.rowP880L12682S16O0 p w inside
  · subst k
    have same : P880L12682S18O0.box = b := Option.some.inj (sourceP880L12682S18O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0023.rowP880L12682S18O0 p w inside
  · subst k
    have same : P880L12682S19O0.box = b := Option.some.inj (sourceP880L12682S19O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0023.rowP880L12682S19O0 p w inside
  · subst k
    have same : P880L12682S21O0.box = b := Option.some.inj (sourceP880L12682S21O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0023.rowP880L12682S21O0 p w inside
  · subst k
    have same : P880L12683S2O0.box = b := Option.some.inj (sourceP880L12683S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0023.rowP880L12683S2O0 p w inside
  · subst k
    have same : P880L12683S7O0.box = b := Option.some.inj (sourceP880L12683S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0023.rowP880L12683S7O0 p w inside
  · subst k
    have same : P880L12683S8O0.box = b := Option.some.inj (sourceP880L12683S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0023.rowP880L12683S8O0 p w inside
  · subst k
    have same : P880L12686S9O0.box = b := Option.some.inj (sourceP880L12686S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0023.rowP880L12686S9O0 p w inside
  · subst k
    have same : P880L12686S10O0.box = b := Option.some.inj (sourceP880L12686S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0023.rowP880L12686S10O0 p w inside
  · subst k
    have same : P880L12686S11O0.box = b := Option.some.inj (sourceP880L12686S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0023.rowP880L12686S11O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0880Block0023
