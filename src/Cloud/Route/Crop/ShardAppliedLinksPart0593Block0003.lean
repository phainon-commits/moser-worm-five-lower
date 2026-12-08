import Cloud.Route.Crop.AppliedLinksPart0593Block0003
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0593Block0003
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((593,1533,2,0),P593L1533S2O0.box),((593,1538,1,0),P593L1538S1O0.box),((593,1541,2,0),P593L1541S2O0.box),((593,1548,1,0),P593L1548S1O0.box),((593,1557,2,0),P593L1557S2O0.box),((593,1558,2,0),P593L1558S2O0.box),((593,1621,1,0),P593L1621S1O0.box),((593,1641,4,0),P593L1641S4O0.box),((593,1780,1,0),P593L1780S1O0.box),((593,1801,4,0),P593L1801S4O0.box),((593,1810,2,0),P593L1810S2O0.box),((593,1923,0,0),P593L1923S0O0.box),((593,1923,1,0),P593L1923S1O0.box),((593,1926,5,0),P593L1926S5O0.box),((593,1928,8,0),P593L1928S8O0.box),((593,1993,1,0),P593L1993S1O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP593L1533S2O0 : source (593,1533,2,0) = some P593L1533S2O0.box := by decide +kernel
theorem sourceP593L1538S1O0 : source (593,1538,1,0) = some P593L1538S1O0.box := by decide +kernel
theorem sourceP593L1541S2O0 : source (593,1541,2,0) = some P593L1541S2O0.box := by decide +kernel
theorem sourceP593L1548S1O0 : source (593,1548,1,0) = some P593L1548S1O0.box := by decide +kernel
theorem sourceP593L1557S2O0 : source (593,1557,2,0) = some P593L1557S2O0.box := by decide +kernel
theorem sourceP593L1558S2O0 : source (593,1558,2,0) = some P593L1558S2O0.box := by decide +kernel
theorem sourceP593L1621S1O0 : source (593,1621,1,0) = some P593L1621S1O0.box := by decide +kernel
theorem sourceP593L1641S4O0 : source (593,1641,4,0) = some P593L1641S4O0.box := by decide +kernel
theorem sourceP593L1780S1O0 : source (593,1780,1,0) = some P593L1780S1O0.box := by decide +kernel
theorem sourceP593L1801S4O0 : source (593,1801,4,0) = some P593L1801S4O0.box := by decide +kernel
theorem sourceP593L1810S2O0 : source (593,1810,2,0) = some P593L1810S2O0.box := by decide +kernel
theorem sourceP593L1923S0O0 : source (593,1923,0,0) = some P593L1923S0O0.box := by decide +kernel
theorem sourceP593L1923S1O0 : source (593,1923,1,0) = some P593L1923S1O0.box := by decide +kernel
theorem sourceP593L1926S5O0 : source (593,1926,5,0) = some P593L1926S5O0.box := by decide +kernel
theorem sourceP593L1928S8O0 : source (593,1928,8,0) = some P593L1928S8O0.box := by decide +kernel
theorem sourceP593L1993S1O0 : source (593,1993,1,0) = some P593L1993S1O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (593,1533,2,0) ∨ k = (593,1538,1,0) ∨ k = (593,1541,2,0) ∨ k = (593,1548,1,0) ∨ k = (593,1557,2,0) ∨ k = (593,1558,2,0) ∨ k = (593,1621,1,0) ∨ k = (593,1641,4,0) ∨ k = (593,1780,1,0) ∨ k = (593,1801,4,0) ∨ k = (593,1810,2,0) ∨ k = (593,1923,0,0) ∨ k = (593,1923,1,0) ∨ k = (593,1926,5,0) ∨ k = (593,1928,8,0) ∨ k = (593,1993,1,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0593.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P593L1533S2O0.box = b := Option.some.inj (sourceP593L1533S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0593Block0003.rowP593L1533S2O0 p w inside
  · subst k
    have same : P593L1538S1O0.box = b := Option.some.inj (sourceP593L1538S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0593Block0003.rowP593L1538S1O0 p w inside
  · subst k
    have same : P593L1541S2O0.box = b := Option.some.inj (sourceP593L1541S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0593Block0003.rowP593L1541S2O0 p w inside
  · subst k
    have same : P593L1548S1O0.box = b := Option.some.inj (sourceP593L1548S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0593Block0003.rowP593L1548S1O0 p w inside
  · subst k
    have same : P593L1557S2O0.box = b := Option.some.inj (sourceP593L1557S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0593Block0003.rowP593L1557S2O0 p w inside
  · subst k
    have same : P593L1558S2O0.box = b := Option.some.inj (sourceP593L1558S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0593Block0003.rowP593L1558S2O0 p w inside
  · subst k
    have same : P593L1621S1O0.box = b := Option.some.inj (sourceP593L1621S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0593Block0003.rowP593L1621S1O0 p w inside
  · subst k
    have same : P593L1641S4O0.box = b := Option.some.inj (sourceP593L1641S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0593Block0003.rowP593L1641S4O0 p w inside
  · subst k
    have same : P593L1780S1O0.box = b := Option.some.inj (sourceP593L1780S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0593Block0003.rowP593L1780S1O0 p w inside
  · subst k
    have same : P593L1801S4O0.box = b := Option.some.inj (sourceP593L1801S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0593Block0003.rowP593L1801S4O0 p w inside
  · subst k
    have same : P593L1810S2O0.box = b := Option.some.inj (sourceP593L1810S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0593Block0003.rowP593L1810S2O0 p w inside
  · subst k
    have same : P593L1923S0O0.box = b := Option.some.inj (sourceP593L1923S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0593Block0003.rowP593L1923S0O0 p w inside
  · subst k
    have same : P593L1923S1O0.box = b := Option.some.inj (sourceP593L1923S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0593Block0003.rowP593L1923S1O0 p w inside
  · subst k
    have same : P593L1926S5O0.box = b := Option.some.inj (sourceP593L1926S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0593Block0003.rowP593L1926S5O0 p w inside
  · subst k
    have same : P593L1928S8O0.box = b := Option.some.inj (sourceP593L1928S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0593Block0003.rowP593L1928S8O0 p w inside
  · subst k
    have same : P593L1993S1O0.box = b := Option.some.inj (sourceP593L1993S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0593Block0003.rowP593L1993S1O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0593Block0003
