import Cloud.Route.Crop.AppliedLinksPart0527Block0027
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0527Block0027
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((527,2445,4,0),P527L2445S4O0.box),((527,2445,5,0),P527L2445S5O0.box),((527,2455,2,0),P527L2455S2O0.box),((527,2455,4,0),P527L2455S4O0.box),((527,2455,6,0),P527L2455S6O0.box),((527,2455,8,0),P527L2455S8O0.box),((527,2455,10,0),P527L2455S10O0.box),((527,2455,13,0),P527L2455S13O0.box),((527,2455,14,0),P527L2455S14O0.box),((527,2457,0,0),P527L2457S0O0.box),((527,2457,1,0),P527L2457S1O0.box),((527,2457,2,0),P527L2457S2O0.box),((527,2458,0,0),P527L2458S0O0.box),((527,2458,1,0),P527L2458S1O0.box),((527,2458,2,0),P527L2458S2O0.box),((527,2459,0,0),P527L2459S0O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP527L2445S4O0 : source (527,2445,4,0) = some P527L2445S4O0.box := by decide +kernel
theorem sourceP527L2445S5O0 : source (527,2445,5,0) = some P527L2445S5O0.box := by decide +kernel
theorem sourceP527L2455S2O0 : source (527,2455,2,0) = some P527L2455S2O0.box := by decide +kernel
theorem sourceP527L2455S4O0 : source (527,2455,4,0) = some P527L2455S4O0.box := by decide +kernel
theorem sourceP527L2455S6O0 : source (527,2455,6,0) = some P527L2455S6O0.box := by decide +kernel
theorem sourceP527L2455S8O0 : source (527,2455,8,0) = some P527L2455S8O0.box := by decide +kernel
theorem sourceP527L2455S10O0 : source (527,2455,10,0) = some P527L2455S10O0.box := by decide +kernel
theorem sourceP527L2455S13O0 : source (527,2455,13,0) = some P527L2455S13O0.box := by decide +kernel
theorem sourceP527L2455S14O0 : source (527,2455,14,0) = some P527L2455S14O0.box := by decide +kernel
theorem sourceP527L2457S0O0 : source (527,2457,0,0) = some P527L2457S0O0.box := by decide +kernel
theorem sourceP527L2457S1O0 : source (527,2457,1,0) = some P527L2457S1O0.box := by decide +kernel
theorem sourceP527L2457S2O0 : source (527,2457,2,0) = some P527L2457S2O0.box := by decide +kernel
theorem sourceP527L2458S0O0 : source (527,2458,0,0) = some P527L2458S0O0.box := by decide +kernel
theorem sourceP527L2458S1O0 : source (527,2458,1,0) = some P527L2458S1O0.box := by decide +kernel
theorem sourceP527L2458S2O0 : source (527,2458,2,0) = some P527L2458S2O0.box := by decide +kernel
theorem sourceP527L2459S0O0 : source (527,2459,0,0) = some P527L2459S0O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (527,2445,4,0) ∨ k = (527,2445,5,0) ∨ k = (527,2455,2,0) ∨ k = (527,2455,4,0) ∨ k = (527,2455,6,0) ∨ k = (527,2455,8,0) ∨ k = (527,2455,10,0) ∨ k = (527,2455,13,0) ∨ k = (527,2455,14,0) ∨ k = (527,2457,0,0) ∨ k = (527,2457,1,0) ∨ k = (527,2457,2,0) ∨ k = (527,2458,0,0) ∨ k = (527,2458,1,0) ∨ k = (527,2458,2,0) ∨ k = (527,2459,0,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0527.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P527L2445S4O0.box = b := Option.some.inj (sourceP527L2445S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0027.rowP527L2445S4O0 p w inside
  · subst k
    have same : P527L2445S5O0.box = b := Option.some.inj (sourceP527L2445S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0027.rowP527L2445S5O0 p w inside
  · subst k
    have same : P527L2455S2O0.box = b := Option.some.inj (sourceP527L2455S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0027.rowP527L2455S2O0 p w inside
  · subst k
    have same : P527L2455S4O0.box = b := Option.some.inj (sourceP527L2455S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0027.rowP527L2455S4O0 p w inside
  · subst k
    have same : P527L2455S6O0.box = b := Option.some.inj (sourceP527L2455S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0027.rowP527L2455S6O0 p w inside
  · subst k
    have same : P527L2455S8O0.box = b := Option.some.inj (sourceP527L2455S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0027.rowP527L2455S8O0 p w inside
  · subst k
    have same : P527L2455S10O0.box = b := Option.some.inj (sourceP527L2455S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0027.rowP527L2455S10O0 p w inside
  · subst k
    have same : P527L2455S13O0.box = b := Option.some.inj (sourceP527L2455S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0027.rowP527L2455S13O0 p w inside
  · subst k
    have same : P527L2455S14O0.box = b := Option.some.inj (sourceP527L2455S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0027.rowP527L2455S14O0 p w inside
  · subst k
    have same : P527L2457S0O0.box = b := Option.some.inj (sourceP527L2457S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0027.rowP527L2457S0O0 p w inside
  · subst k
    have same : P527L2457S1O0.box = b := Option.some.inj (sourceP527L2457S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0027.rowP527L2457S1O0 p w inside
  · subst k
    have same : P527L2457S2O0.box = b := Option.some.inj (sourceP527L2457S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0027.rowP527L2457S2O0 p w inside
  · subst k
    have same : P527L2458S0O0.box = b := Option.some.inj (sourceP527L2458S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0027.rowP527L2458S0O0 p w inside
  · subst k
    have same : P527L2458S1O0.box = b := Option.some.inj (sourceP527L2458S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0027.rowP527L2458S1O0 p w inside
  · subst k
    have same : P527L2458S2O0.box = b := Option.some.inj (sourceP527L2458S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0027.rowP527L2458S2O0 p w inside
  · subst k
    have same : P527L2459S0O0.box = b := Option.some.inj (sourceP527L2459S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0027.rowP527L2459S0O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0527Block0027
