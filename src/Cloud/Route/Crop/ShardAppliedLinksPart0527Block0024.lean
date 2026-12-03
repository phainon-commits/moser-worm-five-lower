import Cloud.Route.Crop.AppliedLinksPart0527Block0024
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0527Block0024
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((527,2318,5,0),P527L2318S5O0.box),((527,2318,6,0),P527L2318S6O0.box),((527,2320,0,0),P527L2320S0O0.box),((527,2320,4,0),P527L2320S4O0.box),((527,2320,6,0),P527L2320S6O0.box),((527,2320,12,0),P527L2320S12O0.box),((527,2320,15,0),P527L2320S15O0.box),((527,2320,16,0),P527L2320S16O0.box),((527,2320,20,0),P527L2320S20O0.box),((527,2320,24,0),P527L2320S24O0.box),((527,2320,25,0),P527L2320S25O0.box),((527,2326,0,0),P527L2326S0O0.box),((527,2326,1,0),P527L2326S1O0.box),((527,2362,0,0),P527L2362S0O0.box),((527,2362,1,0),P527L2362S1O0.box),((527,2362,2,0),P527L2362S2O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP527L2318S5O0 : source (527,2318,5,0) = some P527L2318S5O0.box := by decide +kernel
theorem sourceP527L2318S6O0 : source (527,2318,6,0) = some P527L2318S6O0.box := by decide +kernel
theorem sourceP527L2320S0O0 : source (527,2320,0,0) = some P527L2320S0O0.box := by decide +kernel
theorem sourceP527L2320S4O0 : source (527,2320,4,0) = some P527L2320S4O0.box := by decide +kernel
theorem sourceP527L2320S6O0 : source (527,2320,6,0) = some P527L2320S6O0.box := by decide +kernel
theorem sourceP527L2320S12O0 : source (527,2320,12,0) = some P527L2320S12O0.box := by decide +kernel
theorem sourceP527L2320S15O0 : source (527,2320,15,0) = some P527L2320S15O0.box := by decide +kernel
theorem sourceP527L2320S16O0 : source (527,2320,16,0) = some P527L2320S16O0.box := by decide +kernel
theorem sourceP527L2320S20O0 : source (527,2320,20,0) = some P527L2320S20O0.box := by decide +kernel
theorem sourceP527L2320S24O0 : source (527,2320,24,0) = some P527L2320S24O0.box := by decide +kernel
theorem sourceP527L2320S25O0 : source (527,2320,25,0) = some P527L2320S25O0.box := by decide +kernel
theorem sourceP527L2326S0O0 : source (527,2326,0,0) = some P527L2326S0O0.box := by decide +kernel
theorem sourceP527L2326S1O0 : source (527,2326,1,0) = some P527L2326S1O0.box := by decide +kernel
theorem sourceP527L2362S0O0 : source (527,2362,0,0) = some P527L2362S0O0.box := by decide +kernel
theorem sourceP527L2362S1O0 : source (527,2362,1,0) = some P527L2362S1O0.box := by decide +kernel
theorem sourceP527L2362S2O0 : source (527,2362,2,0) = some P527L2362S2O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (527,2318,5,0) ∨ k = (527,2318,6,0) ∨ k = (527,2320,0,0) ∨ k = (527,2320,4,0) ∨ k = (527,2320,6,0) ∨ k = (527,2320,12,0) ∨ k = (527,2320,15,0) ∨ k = (527,2320,16,0) ∨ k = (527,2320,20,0) ∨ k = (527,2320,24,0) ∨ k = (527,2320,25,0) ∨ k = (527,2326,0,0) ∨ k = (527,2326,1,0) ∨ k = (527,2362,0,0) ∨ k = (527,2362,1,0) ∨ k = (527,2362,2,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0527.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P527L2318S5O0.box = b := Option.some.inj (sourceP527L2318S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0024.rowP527L2318S5O0 p w inside
  · subst k
    have same : P527L2318S6O0.box = b := Option.some.inj (sourceP527L2318S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0024.rowP527L2318S6O0 p w inside
  · subst k
    have same : P527L2320S0O0.box = b := Option.some.inj (sourceP527L2320S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0024.rowP527L2320S0O0 p w inside
  · subst k
    have same : P527L2320S4O0.box = b := Option.some.inj (sourceP527L2320S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0024.rowP527L2320S4O0 p w inside
  · subst k
    have same : P527L2320S6O0.box = b := Option.some.inj (sourceP527L2320S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0024.rowP527L2320S6O0 p w inside
  · subst k
    have same : P527L2320S12O0.box = b := Option.some.inj (sourceP527L2320S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0024.rowP527L2320S12O0 p w inside
  · subst k
    have same : P527L2320S15O0.box = b := Option.some.inj (sourceP527L2320S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0024.rowP527L2320S15O0 p w inside
  · subst k
    have same : P527L2320S16O0.box = b := Option.some.inj (sourceP527L2320S16O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0024.rowP527L2320S16O0 p w inside
  · subst k
    have same : P527L2320S20O0.box = b := Option.some.inj (sourceP527L2320S20O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0024.rowP527L2320S20O0 p w inside
  · subst k
    have same : P527L2320S24O0.box = b := Option.some.inj (sourceP527L2320S24O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0024.rowP527L2320S24O0 p w inside
  · subst k
    have same : P527L2320S25O0.box = b := Option.some.inj (sourceP527L2320S25O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0024.rowP527L2320S25O0 p w inside
  · subst k
    have same : P527L2326S0O0.box = b := Option.some.inj (sourceP527L2326S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0024.rowP527L2326S0O0 p w inside
  · subst k
    have same : P527L2326S1O0.box = b := Option.some.inj (sourceP527L2326S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0024.rowP527L2326S1O0 p w inside
  · subst k
    have same : P527L2362S0O0.box = b := Option.some.inj (sourceP527L2362S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0024.rowP527L2362S0O0 p w inside
  · subst k
    have same : P527L2362S1O0.box = b := Option.some.inj (sourceP527L2362S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0024.rowP527L2362S1O0 p w inside
  · subst k
    have same : P527L2362S2O0.box = b := Option.some.inj (sourceP527L2362S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0527Block0024.rowP527L2362S2O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0527Block0024
