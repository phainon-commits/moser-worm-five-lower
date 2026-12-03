import Cloud.Route.Crop.AppliedLinksPart0894Block0000
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0894Block0000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((894,825,2,0),P894L825S2O0.box),((894,825,9,0),P894L825S9O0.box),((894,1008,1,0),P894L1008S1O0.box),((894,1008,5,0),P894L1008S5O0.box),((894,1016,0,0),P894L1016S0O0.box),((894,1280,9,0),P894L1280S9O0.box),((894,1280,11,0),P894L1280S11O0.box),((894,1280,13,0),P894L1280S13O0.box),((894,1280,15,0),P894L1280S15O0.box),((894,1354,0,0),P894L1354S0O0.box),((894,1354,1,0),P894L1354S1O0.box),((894,1490,0,0),P894L1490S0O0.box),((894,1490,1,0),P894L1490S1O0.box),((894,1570,0,0),P894L1570S0O0.box),((894,1682,0,0),P894L1682S0O0.box),((894,1697,0,0),P894L1697S0O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP894L825S2O0 : source (894,825,2,0) = some P894L825S2O0.box := by decide +kernel
theorem sourceP894L825S9O0 : source (894,825,9,0) = some P894L825S9O0.box := by decide +kernel
theorem sourceP894L1008S1O0 : source (894,1008,1,0) = some P894L1008S1O0.box := by decide +kernel
theorem sourceP894L1008S5O0 : source (894,1008,5,0) = some P894L1008S5O0.box := by decide +kernel
theorem sourceP894L1016S0O0 : source (894,1016,0,0) = some P894L1016S0O0.box := by decide +kernel
theorem sourceP894L1280S9O0 : source (894,1280,9,0) = some P894L1280S9O0.box := by decide +kernel
theorem sourceP894L1280S11O0 : source (894,1280,11,0) = some P894L1280S11O0.box := by decide +kernel
theorem sourceP894L1280S13O0 : source (894,1280,13,0) = some P894L1280S13O0.box := by decide +kernel
theorem sourceP894L1280S15O0 : source (894,1280,15,0) = some P894L1280S15O0.box := by decide +kernel
theorem sourceP894L1354S0O0 : source (894,1354,0,0) = some P894L1354S0O0.box := by decide +kernel
theorem sourceP894L1354S1O0 : source (894,1354,1,0) = some P894L1354S1O0.box := by decide +kernel
theorem sourceP894L1490S0O0 : source (894,1490,0,0) = some P894L1490S0O0.box := by decide +kernel
theorem sourceP894L1490S1O0 : source (894,1490,1,0) = some P894L1490S1O0.box := by decide +kernel
theorem sourceP894L1570S0O0 : source (894,1570,0,0) = some P894L1570S0O0.box := by decide +kernel
theorem sourceP894L1682S0O0 : source (894,1682,0,0) = some P894L1682S0O0.box := by decide +kernel
theorem sourceP894L1697S0O0 : source (894,1697,0,0) = some P894L1697S0O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (894,825,2,0) ∨ k = (894,825,9,0) ∨ k = (894,1008,1,0) ∨ k = (894,1008,5,0) ∨ k = (894,1016,0,0) ∨ k = (894,1280,9,0) ∨ k = (894,1280,11,0) ∨ k = (894,1280,13,0) ∨ k = (894,1280,15,0) ∨ k = (894,1354,0,0) ∨ k = (894,1354,1,0) ∨ k = (894,1490,0,0) ∨ k = (894,1490,1,0) ∨ k = (894,1570,0,0) ∨ k = (894,1682,0,0) ∨ k = (894,1697,0,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0894.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P894L825S2O0.box = b := Option.some.inj (sourceP894L825S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0894Block0000.rowP894L825S2O0 p w inside
  · subst k
    have same : P894L825S9O0.box = b := Option.some.inj (sourceP894L825S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0894Block0000.rowP894L825S9O0 p w inside
  · subst k
    have same : P894L1008S1O0.box = b := Option.some.inj (sourceP894L1008S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0894Block0000.rowP894L1008S1O0 p w inside
  · subst k
    have same : P894L1008S5O0.box = b := Option.some.inj (sourceP894L1008S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0894Block0000.rowP894L1008S5O0 p w inside
  · subst k
    have same : P894L1016S0O0.box = b := Option.some.inj (sourceP894L1016S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0894Block0000.rowP894L1016S0O0 p w inside
  · subst k
    have same : P894L1280S9O0.box = b := Option.some.inj (sourceP894L1280S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0894Block0000.rowP894L1280S9O0 p w inside
  · subst k
    have same : P894L1280S11O0.box = b := Option.some.inj (sourceP894L1280S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0894Block0000.rowP894L1280S11O0 p w inside
  · subst k
    have same : P894L1280S13O0.box = b := Option.some.inj (sourceP894L1280S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0894Block0000.rowP894L1280S13O0 p w inside
  · subst k
    have same : P894L1280S15O0.box = b := Option.some.inj (sourceP894L1280S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0894Block0000.rowP894L1280S15O0 p w inside
  · subst k
    have same : P894L1354S0O0.box = b := Option.some.inj (sourceP894L1354S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0894Block0000.rowP894L1354S0O0 p w inside
  · subst k
    have same : P894L1354S1O0.box = b := Option.some.inj (sourceP894L1354S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0894Block0000.rowP894L1354S1O0 p w inside
  · subst k
    have same : P894L1490S0O0.box = b := Option.some.inj (sourceP894L1490S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0894Block0000.rowP894L1490S0O0 p w inside
  · subst k
    have same : P894L1490S1O0.box = b := Option.some.inj (sourceP894L1490S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0894Block0000.rowP894L1490S1O0 p w inside
  · subst k
    have same : P894L1570S0O0.box = b := Option.some.inj (sourceP894L1570S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0894Block0000.rowP894L1570S0O0 p w inside
  · subst k
    have same : P894L1682S0O0.box = b := Option.some.inj (sourceP894L1682S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0894Block0000.rowP894L1682S0O0 p w inside
  · subst k
    have same : P894L1697S0O0.box = b := Option.some.inj (sourceP894L1697S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0894Block0000.rowP894L1697S0O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0894Block0000
