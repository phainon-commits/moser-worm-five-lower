import Cloud.Route.Crop.AppliedLinksPart0515Block0010
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0515Block0010
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((515,1655,14,0),P515L1655S14O0.box),((515,1658,0,0),P515L1658S0O0.box),((515,1690,4,0),P515L1690S4O0.box),((515,1690,5,0),P515L1690S5O0.box),((515,1690,6,0),P515L1690S6O0.box),((515,1690,7,0),P515L1690S7O0.box),((515,1690,8,0),P515L1690S8O0.box),((515,1690,9,0),P515L1690S9O0.box),((515,1690,10,0),P515L1690S10O0.box),((515,1690,11,0),P515L1690S11O0.box),((515,1690,12,0),P515L1690S12O0.box),((515,1691,8,0),P515L1691S8O0.box),((515,1691,9,0),P515L1691S9O0.box),((515,1691,10,0),P515L1691S10O0.box),((515,1691,11,0),P515L1691S11O0.box),((515,1691,12,0),P515L1691S12O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP515L1655S14O0 : source (515,1655,14,0) = some P515L1655S14O0.box := by decide +kernel
theorem sourceP515L1658S0O0 : source (515,1658,0,0) = some P515L1658S0O0.box := by decide +kernel
theorem sourceP515L1690S4O0 : source (515,1690,4,0) = some P515L1690S4O0.box := by decide +kernel
theorem sourceP515L1690S5O0 : source (515,1690,5,0) = some P515L1690S5O0.box := by decide +kernel
theorem sourceP515L1690S6O0 : source (515,1690,6,0) = some P515L1690S6O0.box := by decide +kernel
theorem sourceP515L1690S7O0 : source (515,1690,7,0) = some P515L1690S7O0.box := by decide +kernel
theorem sourceP515L1690S8O0 : source (515,1690,8,0) = some P515L1690S8O0.box := by decide +kernel
theorem sourceP515L1690S9O0 : source (515,1690,9,0) = some P515L1690S9O0.box := by decide +kernel
theorem sourceP515L1690S10O0 : source (515,1690,10,0) = some P515L1690S10O0.box := by decide +kernel
theorem sourceP515L1690S11O0 : source (515,1690,11,0) = some P515L1690S11O0.box := by decide +kernel
theorem sourceP515L1690S12O0 : source (515,1690,12,0) = some P515L1690S12O0.box := by decide +kernel
theorem sourceP515L1691S8O0 : source (515,1691,8,0) = some P515L1691S8O0.box := by decide +kernel
theorem sourceP515L1691S9O0 : source (515,1691,9,0) = some P515L1691S9O0.box := by decide +kernel
theorem sourceP515L1691S10O0 : source (515,1691,10,0) = some P515L1691S10O0.box := by decide +kernel
theorem sourceP515L1691S11O0 : source (515,1691,11,0) = some P515L1691S11O0.box := by decide +kernel
theorem sourceP515L1691S12O0 : source (515,1691,12,0) = some P515L1691S12O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (515,1655,14,0) ∨ k = (515,1658,0,0) ∨ k = (515,1690,4,0) ∨ k = (515,1690,5,0) ∨ k = (515,1690,6,0) ∨ k = (515,1690,7,0) ∨ k = (515,1690,8,0) ∨ k = (515,1690,9,0) ∨ k = (515,1690,10,0) ∨ k = (515,1690,11,0) ∨ k = (515,1690,12,0) ∨ k = (515,1691,8,0) ∨ k = (515,1691,9,0) ∨ k = (515,1691,10,0) ∨ k = (515,1691,11,0) ∨ k = (515,1691,12,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0515.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P515L1655S14O0.box = b := Option.some.inj (sourceP515L1655S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0010.rowP515L1655S14O0 p w inside
  · subst k
    have same : P515L1658S0O0.box = b := Option.some.inj (sourceP515L1658S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0010.rowP515L1658S0O0 p w inside
  · subst k
    have same : P515L1690S4O0.box = b := Option.some.inj (sourceP515L1690S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0010.rowP515L1690S4O0 p w inside
  · subst k
    have same : P515L1690S5O0.box = b := Option.some.inj (sourceP515L1690S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0010.rowP515L1690S5O0 p w inside
  · subst k
    have same : P515L1690S6O0.box = b := Option.some.inj (sourceP515L1690S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0010.rowP515L1690S6O0 p w inside
  · subst k
    have same : P515L1690S7O0.box = b := Option.some.inj (sourceP515L1690S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0010.rowP515L1690S7O0 p w inside
  · subst k
    have same : P515L1690S8O0.box = b := Option.some.inj (sourceP515L1690S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0010.rowP515L1690S8O0 p w inside
  · subst k
    have same : P515L1690S9O0.box = b := Option.some.inj (sourceP515L1690S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0010.rowP515L1690S9O0 p w inside
  · subst k
    have same : P515L1690S10O0.box = b := Option.some.inj (sourceP515L1690S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0010.rowP515L1690S10O0 p w inside
  · subst k
    have same : P515L1690S11O0.box = b := Option.some.inj (sourceP515L1690S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0010.rowP515L1690S11O0 p w inside
  · subst k
    have same : P515L1690S12O0.box = b := Option.some.inj (sourceP515L1690S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0010.rowP515L1690S12O0 p w inside
  · subst k
    have same : P515L1691S8O0.box = b := Option.some.inj (sourceP515L1691S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0010.rowP515L1691S8O0 p w inside
  · subst k
    have same : P515L1691S9O0.box = b := Option.some.inj (sourceP515L1691S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0010.rowP515L1691S9O0 p w inside
  · subst k
    have same : P515L1691S10O0.box = b := Option.some.inj (sourceP515L1691S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0010.rowP515L1691S10O0 p w inside
  · subst k
    have same : P515L1691S11O0.box = b := Option.some.inj (sourceP515L1691S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0010.rowP515L1691S11O0 p w inside
  · subst k
    have same : P515L1691S12O0.box = b := Option.some.inj (sourceP515L1691S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0010.rowP515L1691S12O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0515Block0010
