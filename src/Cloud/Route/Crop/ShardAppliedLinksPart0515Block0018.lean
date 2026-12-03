import Cloud.Route.Crop.AppliedLinksPart0515Block0018
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0515Block0018
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((515,2179,12,0),P515L2179S12O0.box),((515,2179,13,0),P515L2179S13O0.box),((515,2179,14,0),P515L2179S14O0.box),((515,2179,15,0),P515L2179S15O0.box),((515,2179,16,0),P515L2179S16O0.box),((515,2179,17,0),P515L2179S17O0.box),((515,2179,18,0),P515L2179S18O0.box),((515,2182,0,0),P515L2182S0O0.box),((515,2182,1,0),P515L2182S1O0.box),((515,2182,7,0),P515L2182S7O0.box),((515,2182,11,0),P515L2182S11O0.box),((515,2194,0,0),P515L2194S0O0.box),((515,2194,5,0),P515L2194S5O0.box),((515,2266,1,0),P515L2266S1O0.box),((515,2326,2,0),P515L2326S2O0.box),((515,2326,4,0),P515L2326S4O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP515L2179S12O0 : source (515,2179,12,0) = some P515L2179S12O0.box := by decide +kernel
theorem sourceP515L2179S13O0 : source (515,2179,13,0) = some P515L2179S13O0.box := by decide +kernel
theorem sourceP515L2179S14O0 : source (515,2179,14,0) = some P515L2179S14O0.box := by decide +kernel
theorem sourceP515L2179S15O0 : source (515,2179,15,0) = some P515L2179S15O0.box := by decide +kernel
theorem sourceP515L2179S16O0 : source (515,2179,16,0) = some P515L2179S16O0.box := by decide +kernel
theorem sourceP515L2179S17O0 : source (515,2179,17,0) = some P515L2179S17O0.box := by decide +kernel
theorem sourceP515L2179S18O0 : source (515,2179,18,0) = some P515L2179S18O0.box := by decide +kernel
theorem sourceP515L2182S0O0 : source (515,2182,0,0) = some P515L2182S0O0.box := by decide +kernel
theorem sourceP515L2182S1O0 : source (515,2182,1,0) = some P515L2182S1O0.box := by decide +kernel
theorem sourceP515L2182S7O0 : source (515,2182,7,0) = some P515L2182S7O0.box := by decide +kernel
theorem sourceP515L2182S11O0 : source (515,2182,11,0) = some P515L2182S11O0.box := by decide +kernel
theorem sourceP515L2194S0O0 : source (515,2194,0,0) = some P515L2194S0O0.box := by decide +kernel
theorem sourceP515L2194S5O0 : source (515,2194,5,0) = some P515L2194S5O0.box := by decide +kernel
theorem sourceP515L2266S1O0 : source (515,2266,1,0) = some P515L2266S1O0.box := by decide +kernel
theorem sourceP515L2326S2O0 : source (515,2326,2,0) = some P515L2326S2O0.box := by decide +kernel
theorem sourceP515L2326S4O0 : source (515,2326,4,0) = some P515L2326S4O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (515,2179,12,0) ∨ k = (515,2179,13,0) ∨ k = (515,2179,14,0) ∨ k = (515,2179,15,0) ∨ k = (515,2179,16,0) ∨ k = (515,2179,17,0) ∨ k = (515,2179,18,0) ∨ k = (515,2182,0,0) ∨ k = (515,2182,1,0) ∨ k = (515,2182,7,0) ∨ k = (515,2182,11,0) ∨ k = (515,2194,0,0) ∨ k = (515,2194,5,0) ∨ k = (515,2266,1,0) ∨ k = (515,2326,2,0) ∨ k = (515,2326,4,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0515.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P515L2179S12O0.box = b := Option.some.inj (sourceP515L2179S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0018.rowP515L2179S12O0 p w inside
  · subst k
    have same : P515L2179S13O0.box = b := Option.some.inj (sourceP515L2179S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0018.rowP515L2179S13O0 p w inside
  · subst k
    have same : P515L2179S14O0.box = b := Option.some.inj (sourceP515L2179S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0018.rowP515L2179S14O0 p w inside
  · subst k
    have same : P515L2179S15O0.box = b := Option.some.inj (sourceP515L2179S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0018.rowP515L2179S15O0 p w inside
  · subst k
    have same : P515L2179S16O0.box = b := Option.some.inj (sourceP515L2179S16O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0018.rowP515L2179S16O0 p w inside
  · subst k
    have same : P515L2179S17O0.box = b := Option.some.inj (sourceP515L2179S17O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0018.rowP515L2179S17O0 p w inside
  · subst k
    have same : P515L2179S18O0.box = b := Option.some.inj (sourceP515L2179S18O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0018.rowP515L2179S18O0 p w inside
  · subst k
    have same : P515L2182S0O0.box = b := Option.some.inj (sourceP515L2182S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0018.rowP515L2182S0O0 p w inside
  · subst k
    have same : P515L2182S1O0.box = b := Option.some.inj (sourceP515L2182S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0018.rowP515L2182S1O0 p w inside
  · subst k
    have same : P515L2182S7O0.box = b := Option.some.inj (sourceP515L2182S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0018.rowP515L2182S7O0 p w inside
  · subst k
    have same : P515L2182S11O0.box = b := Option.some.inj (sourceP515L2182S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0018.rowP515L2182S11O0 p w inside
  · subst k
    have same : P515L2194S0O0.box = b := Option.some.inj (sourceP515L2194S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0018.rowP515L2194S0O0 p w inside
  · subst k
    have same : P515L2194S5O0.box = b := Option.some.inj (sourceP515L2194S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0018.rowP515L2194S5O0 p w inside
  · subst k
    have same : P515L2266S1O0.box = b := Option.some.inj (sourceP515L2266S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0018.rowP515L2266S1O0 p w inside
  · subst k
    have same : P515L2326S2O0.box = b := Option.some.inj (sourceP515L2326S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0018.rowP515L2326S2O0 p w inside
  · subst k
    have same : P515L2326S4O0.box = b := Option.some.inj (sourceP515L2326S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0018.rowP515L2326S4O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0515Block0018
