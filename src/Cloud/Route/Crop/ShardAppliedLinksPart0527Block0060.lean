import Cloud.Route.Crop.AppliedLinksPart0527Block0060
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0527Block0060
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((527,5043,15,0),P527L5043S15O0.box),((527,5043,16,0),P527L5043S16O0.box),((527,5043,17,0),P527L5043S17O0.box),((527,5043,21,0),P527L5043S21O0.box),((527,5043,22,0),P527L5043S22O0.box),((527,5043,23,0),P527L5043S23O0.box),((527,5043,24,0),P527L5043S24O0.box),((527,5043,25,0),P527L5043S25O0.box),((527,5052,0,0),P527L5052S0O0.box),((527,5053,0,0),P527L5053S0O0.box),((527,5053,1,0),P527L5053S1O0.box),((527,5053,2,0),P527L5053S2O0.box),((527,5053,4,0),P527L5053S4O0.box),((527,5053,5,0),P527L5053S5O0.box),((527,5142,0,0),P527L5142S0O0.box),((527,5142,1,0),P527L5142S1O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP527L5043S15O0 : source (527,5043,15,0) = some P527L5043S15O0.box := by decide +kernel
theorem sourceP527L5043S16O0 : source (527,5043,16,0) = some P527L5043S16O0.box := by decide +kernel
theorem sourceP527L5043S17O0 : source (527,5043,17,0) = some P527L5043S17O0.box := by decide +kernel
theorem sourceP527L5043S21O0 : source (527,5043,21,0) = some P527L5043S21O0.box := by decide +kernel
theorem sourceP527L5043S22O0 : source (527,5043,22,0) = some P527L5043S22O0.box := by decide +kernel
theorem sourceP527L5043S23O0 : source (527,5043,23,0) = some P527L5043S23O0.box := by decide +kernel
theorem sourceP527L5043S24O0 : source (527,5043,24,0) = some P527L5043S24O0.box := by decide +kernel
theorem sourceP527L5043S25O0 : source (527,5043,25,0) = some P527L5043S25O0.box := by decide +kernel
theorem sourceP527L5052S0O0 : source (527,5052,0,0) = some P527L5052S0O0.box := by decide +kernel
theorem sourceP527L5053S0O0 : source (527,5053,0,0) = some P527L5053S0O0.box := by decide +kernel
theorem sourceP527L5053S1O0 : source (527,5053,1,0) = some P527L5053S1O0.box := by decide +kernel
theorem sourceP527L5053S2O0 : source (527,5053,2,0) = some P527L5053S2O0.box := by decide +kernel
theorem sourceP527L5053S4O0 : source (527,5053,4,0) = some P527L5053S4O0.box := by decide +kernel
theorem sourceP527L5053S5O0 : source (527,5053,5,0) = some P527L5053S5O0.box := by decide +kernel
theorem sourceP527L5142S0O0 : source (527,5142,0,0) = some P527L5142S0O0.box := by decide +kernel
theorem sourceP527L5142S1O0 : source (527,5142,1,0) = some P527L5142S1O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (527,5043,15,0) ∨ k = (527,5043,16,0) ∨ k = (527,5043,17,0) ∨ k = (527,5043,21,0) ∨ k = (527,5043,22,0) ∨ k = (527,5043,23,0) ∨ k = (527,5043,24,0) ∨ k = (527,5043,25,0) ∨ k = (527,5052,0,0) ∨ k = (527,5053,0,0) ∨ k = (527,5053,1,0) ∨ k = (527,5053,2,0) ∨ k = (527,5053,4,0) ∨ k = (527,5053,5,0) ∨ k = (527,5142,0,0) ∨ k = (527,5142,1,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0527.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P527L5043S15O0.box = b := Option.some.inj (sourceP527L5043S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0060.rowP527L5043S15O0 p w inside
  · subst k
    have same : P527L5043S16O0.box = b := Option.some.inj (sourceP527L5043S16O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0060.rowP527L5043S16O0 p w inside
  · subst k
    have same : P527L5043S17O0.box = b := Option.some.inj (sourceP527L5043S17O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0060.rowP527L5043S17O0 p w inside
  · subst k
    have same : P527L5043S21O0.box = b := Option.some.inj (sourceP527L5043S21O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0060.rowP527L5043S21O0 p w inside
  · subst k
    have same : P527L5043S22O0.box = b := Option.some.inj (sourceP527L5043S22O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0060.rowP527L5043S22O0 p w inside
  · subst k
    have same : P527L5043S23O0.box = b := Option.some.inj (sourceP527L5043S23O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0060.rowP527L5043S23O0 p w inside
  · subst k
    have same : P527L5043S24O0.box = b := Option.some.inj (sourceP527L5043S24O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0060.rowP527L5043S24O0 p w inside
  · subst k
    have same : P527L5043S25O0.box = b := Option.some.inj (sourceP527L5043S25O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0060.rowP527L5043S25O0 p w inside
  · subst k
    have same : P527L5052S0O0.box = b := Option.some.inj (sourceP527L5052S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0060.rowP527L5052S0O0 p w inside
  · subst k
    have same : P527L5053S0O0.box = b := Option.some.inj (sourceP527L5053S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0060.rowP527L5053S0O0 p w inside
  · subst k
    have same : P527L5053S1O0.box = b := Option.some.inj (sourceP527L5053S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0060.rowP527L5053S1O0 p w inside
  · subst k
    have same : P527L5053S2O0.box = b := Option.some.inj (sourceP527L5053S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0060.rowP527L5053S2O0 p w inside
  · subst k
    have same : P527L5053S4O0.box = b := Option.some.inj (sourceP527L5053S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0060.rowP527L5053S4O0 p w inside
  · subst k
    have same : P527L5053S5O0.box = b := Option.some.inj (sourceP527L5053S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0060.rowP527L5053S5O0 p w inside
  · subst k
    have same : P527L5142S0O0.box = b := Option.some.inj (sourceP527L5142S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0060.rowP527L5142S0O0 p w inside
  · subst k
    have same : P527L5142S1O0.box = b := Option.some.inj (sourceP527L5142S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0060.rowP527L5142S1O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0527Block0060
