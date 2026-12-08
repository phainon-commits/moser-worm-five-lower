import Cloud.Route.Crop.AppliedLinksPart0515Block0011
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0515Block0011
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((515,1691,13,0),P515L1691S13O0.box),((515,1691,14,0),P515L1691S14O0.box),((515,1691,15,0),P515L1691S15O0.box),((515,1691,16,0),P515L1691S16O0.box),((515,1691,17,0),P515L1691S17O0.box),((515,1692,2,0),P515L1692S2O0.box),((515,1692,3,0),P515L1692S3O0.box),((515,1692,4,0),P515L1692S4O0.box),((515,1692,5,0),P515L1692S5O0.box),((515,1692,6,0),P515L1692S6O0.box),((515,1692,7,0),P515L1692S7O0.box),((515,1692,8,0),P515L1692S8O0.box),((515,1692,9,0),P515L1692S9O0.box),((515,1700,1,0),P515L1700S1O0.box),((515,1700,2,0),P515L1700S2O0.box),((515,1757,0,0),P515L1757S0O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP515L1691S13O0 : source (515,1691,13,0) = some P515L1691S13O0.box := by decide +kernel
theorem sourceP515L1691S14O0 : source (515,1691,14,0) = some P515L1691S14O0.box := by decide +kernel
theorem sourceP515L1691S15O0 : source (515,1691,15,0) = some P515L1691S15O0.box := by decide +kernel
theorem sourceP515L1691S16O0 : source (515,1691,16,0) = some P515L1691S16O0.box := by decide +kernel
theorem sourceP515L1691S17O0 : source (515,1691,17,0) = some P515L1691S17O0.box := by decide +kernel
theorem sourceP515L1692S2O0 : source (515,1692,2,0) = some P515L1692S2O0.box := by decide +kernel
theorem sourceP515L1692S3O0 : source (515,1692,3,0) = some P515L1692S3O0.box := by decide +kernel
theorem sourceP515L1692S4O0 : source (515,1692,4,0) = some P515L1692S4O0.box := by decide +kernel
theorem sourceP515L1692S5O0 : source (515,1692,5,0) = some P515L1692S5O0.box := by decide +kernel
theorem sourceP515L1692S6O0 : source (515,1692,6,0) = some P515L1692S6O0.box := by decide +kernel
theorem sourceP515L1692S7O0 : source (515,1692,7,0) = some P515L1692S7O0.box := by decide +kernel
theorem sourceP515L1692S8O0 : source (515,1692,8,0) = some P515L1692S8O0.box := by decide +kernel
theorem sourceP515L1692S9O0 : source (515,1692,9,0) = some P515L1692S9O0.box := by decide +kernel
theorem sourceP515L1700S1O0 : source (515,1700,1,0) = some P515L1700S1O0.box := by decide +kernel
theorem sourceP515L1700S2O0 : source (515,1700,2,0) = some P515L1700S2O0.box := by decide +kernel
theorem sourceP515L1757S0O0 : source (515,1757,0,0) = some P515L1757S0O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (515,1691,13,0) ∨ k = (515,1691,14,0) ∨ k = (515,1691,15,0) ∨ k = (515,1691,16,0) ∨ k = (515,1691,17,0) ∨ k = (515,1692,2,0) ∨ k = (515,1692,3,0) ∨ k = (515,1692,4,0) ∨ k = (515,1692,5,0) ∨ k = (515,1692,6,0) ∨ k = (515,1692,7,0) ∨ k = (515,1692,8,0) ∨ k = (515,1692,9,0) ∨ k = (515,1700,1,0) ∨ k = (515,1700,2,0) ∨ k = (515,1757,0,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0515.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P515L1691S13O0.box = b := Option.some.inj (sourceP515L1691S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0011.rowP515L1691S13O0 p w inside
  · subst k
    have same : P515L1691S14O0.box = b := Option.some.inj (sourceP515L1691S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0011.rowP515L1691S14O0 p w inside
  · subst k
    have same : P515L1691S15O0.box = b := Option.some.inj (sourceP515L1691S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0011.rowP515L1691S15O0 p w inside
  · subst k
    have same : P515L1691S16O0.box = b := Option.some.inj (sourceP515L1691S16O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0011.rowP515L1691S16O0 p w inside
  · subst k
    have same : P515L1691S17O0.box = b := Option.some.inj (sourceP515L1691S17O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0011.rowP515L1691S17O0 p w inside
  · subst k
    have same : P515L1692S2O0.box = b := Option.some.inj (sourceP515L1692S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0011.rowP515L1692S2O0 p w inside
  · subst k
    have same : P515L1692S3O0.box = b := Option.some.inj (sourceP515L1692S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0011.rowP515L1692S3O0 p w inside
  · subst k
    have same : P515L1692S4O0.box = b := Option.some.inj (sourceP515L1692S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0011.rowP515L1692S4O0 p w inside
  · subst k
    have same : P515L1692S5O0.box = b := Option.some.inj (sourceP515L1692S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0011.rowP515L1692S5O0 p w inside
  · subst k
    have same : P515L1692S6O0.box = b := Option.some.inj (sourceP515L1692S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0011.rowP515L1692S6O0 p w inside
  · subst k
    have same : P515L1692S7O0.box = b := Option.some.inj (sourceP515L1692S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0011.rowP515L1692S7O0 p w inside
  · subst k
    have same : P515L1692S8O0.box = b := Option.some.inj (sourceP515L1692S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0011.rowP515L1692S8O0 p w inside
  · subst k
    have same : P515L1692S9O0.box = b := Option.some.inj (sourceP515L1692S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0011.rowP515L1692S9O0 p w inside
  · subst k
    have same : P515L1700S1O0.box = b := Option.some.inj (sourceP515L1700S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0011.rowP515L1700S1O0 p w inside
  · subst k
    have same : P515L1700S2O0.box = b := Option.some.inj (sourceP515L1700S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0011.rowP515L1700S2O0 p w inside
  · subst k
    have same : P515L1757S0O0.box = b := Option.some.inj (sourceP515L1757S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0011.rowP515L1757S0O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0515Block0011
