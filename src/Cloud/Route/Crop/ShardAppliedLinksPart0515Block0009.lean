import Cloud.Route.Crop.AppliedLinksPart0515Block0009
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0515Block0009
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((515,1654,1,0),P515L1654S1O0.box),((515,1654,2,0),P515L1654S2O0.box),((515,1654,6,0),P515L1654S6O0.box),((515,1654,7,0),P515L1654S7O0.box),((515,1654,8,0),P515L1654S8O0.box),((515,1654,9,0),P515L1654S9O0.box),((515,1654,11,0),P515L1654S11O0.box),((515,1654,14,0),P515L1654S14O0.box),((515,1654,15,0),P515L1654S15O0.box),((515,1654,18,0),P515L1654S18O0.box),((515,1654,19,0),P515L1654S19O0.box),((515,1655,5,0),P515L1655S5O0.box),((515,1655,6,0),P515L1655S6O0.box),((515,1655,11,0),P515L1655S11O0.box),((515,1655,12,0),P515L1655S12O0.box),((515,1655,13,0),P515L1655S13O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP515L1654S1O0 : source (515,1654,1,0) = some P515L1654S1O0.box := by decide +kernel
theorem sourceP515L1654S2O0 : source (515,1654,2,0) = some P515L1654S2O0.box := by decide +kernel
theorem sourceP515L1654S6O0 : source (515,1654,6,0) = some P515L1654S6O0.box := by decide +kernel
theorem sourceP515L1654S7O0 : source (515,1654,7,0) = some P515L1654S7O0.box := by decide +kernel
theorem sourceP515L1654S8O0 : source (515,1654,8,0) = some P515L1654S8O0.box := by decide +kernel
theorem sourceP515L1654S9O0 : source (515,1654,9,0) = some P515L1654S9O0.box := by decide +kernel
theorem sourceP515L1654S11O0 : source (515,1654,11,0) = some P515L1654S11O0.box := by decide +kernel
theorem sourceP515L1654S14O0 : source (515,1654,14,0) = some P515L1654S14O0.box := by decide +kernel
theorem sourceP515L1654S15O0 : source (515,1654,15,0) = some P515L1654S15O0.box := by decide +kernel
theorem sourceP515L1654S18O0 : source (515,1654,18,0) = some P515L1654S18O0.box := by decide +kernel
theorem sourceP515L1654S19O0 : source (515,1654,19,0) = some P515L1654S19O0.box := by decide +kernel
theorem sourceP515L1655S5O0 : source (515,1655,5,0) = some P515L1655S5O0.box := by decide +kernel
theorem sourceP515L1655S6O0 : source (515,1655,6,0) = some P515L1655S6O0.box := by decide +kernel
theorem sourceP515L1655S11O0 : source (515,1655,11,0) = some P515L1655S11O0.box := by decide +kernel
theorem sourceP515L1655S12O0 : source (515,1655,12,0) = some P515L1655S12O0.box := by decide +kernel
theorem sourceP515L1655S13O0 : source (515,1655,13,0) = some P515L1655S13O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (515,1654,1,0) ∨ k = (515,1654,2,0) ∨ k = (515,1654,6,0) ∨ k = (515,1654,7,0) ∨ k = (515,1654,8,0) ∨ k = (515,1654,9,0) ∨ k = (515,1654,11,0) ∨ k = (515,1654,14,0) ∨ k = (515,1654,15,0) ∨ k = (515,1654,18,0) ∨ k = (515,1654,19,0) ∨ k = (515,1655,5,0) ∨ k = (515,1655,6,0) ∨ k = (515,1655,11,0) ∨ k = (515,1655,12,0) ∨ k = (515,1655,13,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0515.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P515L1654S1O0.box = b := Option.some.inj (sourceP515L1654S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0009.rowP515L1654S1O0 p w inside
  · subst k
    have same : P515L1654S2O0.box = b := Option.some.inj (sourceP515L1654S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0009.rowP515L1654S2O0 p w inside
  · subst k
    have same : P515L1654S6O0.box = b := Option.some.inj (sourceP515L1654S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0009.rowP515L1654S6O0 p w inside
  · subst k
    have same : P515L1654S7O0.box = b := Option.some.inj (sourceP515L1654S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0009.rowP515L1654S7O0 p w inside
  · subst k
    have same : P515L1654S8O0.box = b := Option.some.inj (sourceP515L1654S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0009.rowP515L1654S8O0 p w inside
  · subst k
    have same : P515L1654S9O0.box = b := Option.some.inj (sourceP515L1654S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0009.rowP515L1654S9O0 p w inside
  · subst k
    have same : P515L1654S11O0.box = b := Option.some.inj (sourceP515L1654S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0009.rowP515L1654S11O0 p w inside
  · subst k
    have same : P515L1654S14O0.box = b := Option.some.inj (sourceP515L1654S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0009.rowP515L1654S14O0 p w inside
  · subst k
    have same : P515L1654S15O0.box = b := Option.some.inj (sourceP515L1654S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0009.rowP515L1654S15O0 p w inside
  · subst k
    have same : P515L1654S18O0.box = b := Option.some.inj (sourceP515L1654S18O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0009.rowP515L1654S18O0 p w inside
  · subst k
    have same : P515L1654S19O0.box = b := Option.some.inj (sourceP515L1654S19O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0009.rowP515L1654S19O0 p w inside
  · subst k
    have same : P515L1655S5O0.box = b := Option.some.inj (sourceP515L1655S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0009.rowP515L1655S5O0 p w inside
  · subst k
    have same : P515L1655S6O0.box = b := Option.some.inj (sourceP515L1655S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0009.rowP515L1655S6O0 p w inside
  · subst k
    have same : P515L1655S11O0.box = b := Option.some.inj (sourceP515L1655S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0009.rowP515L1655S11O0 p w inside
  · subst k
    have same : P515L1655S12O0.box = b := Option.some.inj (sourceP515L1655S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0009.rowP515L1655S12O0 p w inside
  · subst k
    have same : P515L1655S13O0.box = b := Option.some.inj (sourceP515L1655S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0009.rowP515L1655S13O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0515Block0009
