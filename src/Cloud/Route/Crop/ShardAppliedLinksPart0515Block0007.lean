import Cloud.Route.Crop.AppliedLinksPart0515Block0007
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0515Block0007
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((515,1565,0,0),P515L1565S0O0.box),((515,1565,1,0),P515L1565S1O0.box),((515,1597,2,0),P515L1597S2O0.box),((515,1597,4,0),P515L1597S4O0.box),((515,1597,6,0),P515L1597S6O0.box),((515,1597,7,0),P515L1597S7O0.box),((515,1598,3,0),P515L1598S3O0.box),((515,1598,5,0),P515L1598S5O0.box),((515,1598,7,0),P515L1598S7O0.box),((515,1604,11,0),P515L1604S11O0.box),((515,1618,1,0),P515L1618S1O0.box),((515,1618,3,0),P515L1618S3O0.box),((515,1622,25,0),P515L1622S25O0.box),((515,1623,25,0),P515L1623S25O0.box),((515,1623,27,0),P515L1623S27O0.box),((515,1623,30,0),P515L1623S30O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP515L1565S0O0 : source (515,1565,0,0) = some P515L1565S0O0.box := by decide +kernel
theorem sourceP515L1565S1O0 : source (515,1565,1,0) = some P515L1565S1O0.box := by decide +kernel
theorem sourceP515L1597S2O0 : source (515,1597,2,0) = some P515L1597S2O0.box := by decide +kernel
theorem sourceP515L1597S4O0 : source (515,1597,4,0) = some P515L1597S4O0.box := by decide +kernel
theorem sourceP515L1597S6O0 : source (515,1597,6,0) = some P515L1597S6O0.box := by decide +kernel
theorem sourceP515L1597S7O0 : source (515,1597,7,0) = some P515L1597S7O0.box := by decide +kernel
theorem sourceP515L1598S3O0 : source (515,1598,3,0) = some P515L1598S3O0.box := by decide +kernel
theorem sourceP515L1598S5O0 : source (515,1598,5,0) = some P515L1598S5O0.box := by decide +kernel
theorem sourceP515L1598S7O0 : source (515,1598,7,0) = some P515L1598S7O0.box := by decide +kernel
theorem sourceP515L1604S11O0 : source (515,1604,11,0) = some P515L1604S11O0.box := by decide +kernel
theorem sourceP515L1618S1O0 : source (515,1618,1,0) = some P515L1618S1O0.box := by decide +kernel
theorem sourceP515L1618S3O0 : source (515,1618,3,0) = some P515L1618S3O0.box := by decide +kernel
theorem sourceP515L1622S25O0 : source (515,1622,25,0) = some P515L1622S25O0.box := by decide +kernel
theorem sourceP515L1623S25O0 : source (515,1623,25,0) = some P515L1623S25O0.box := by decide +kernel
theorem sourceP515L1623S27O0 : source (515,1623,27,0) = some P515L1623S27O0.box := by decide +kernel
theorem sourceP515L1623S30O0 : source (515,1623,30,0) = some P515L1623S30O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (515,1565,0,0) ∨ k = (515,1565,1,0) ∨ k = (515,1597,2,0) ∨ k = (515,1597,4,0) ∨ k = (515,1597,6,0) ∨ k = (515,1597,7,0) ∨ k = (515,1598,3,0) ∨ k = (515,1598,5,0) ∨ k = (515,1598,7,0) ∨ k = (515,1604,11,0) ∨ k = (515,1618,1,0) ∨ k = (515,1618,3,0) ∨ k = (515,1622,25,0) ∨ k = (515,1623,25,0) ∨ k = (515,1623,27,0) ∨ k = (515,1623,30,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0515.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P515L1565S0O0.box = b := Option.some.inj (sourceP515L1565S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0007.rowP515L1565S0O0 p w inside
  · subst k
    have same : P515L1565S1O0.box = b := Option.some.inj (sourceP515L1565S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0007.rowP515L1565S1O0 p w inside
  · subst k
    have same : P515L1597S2O0.box = b := Option.some.inj (sourceP515L1597S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0007.rowP515L1597S2O0 p w inside
  · subst k
    have same : P515L1597S4O0.box = b := Option.some.inj (sourceP515L1597S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0007.rowP515L1597S4O0 p w inside
  · subst k
    have same : P515L1597S6O0.box = b := Option.some.inj (sourceP515L1597S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0007.rowP515L1597S6O0 p w inside
  · subst k
    have same : P515L1597S7O0.box = b := Option.some.inj (sourceP515L1597S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0007.rowP515L1597S7O0 p w inside
  · subst k
    have same : P515L1598S3O0.box = b := Option.some.inj (sourceP515L1598S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0007.rowP515L1598S3O0 p w inside
  · subst k
    have same : P515L1598S5O0.box = b := Option.some.inj (sourceP515L1598S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0007.rowP515L1598S5O0 p w inside
  · subst k
    have same : P515L1598S7O0.box = b := Option.some.inj (sourceP515L1598S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0007.rowP515L1598S7O0 p w inside
  · subst k
    have same : P515L1604S11O0.box = b := Option.some.inj (sourceP515L1604S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0007.rowP515L1604S11O0 p w inside
  · subst k
    have same : P515L1618S1O0.box = b := Option.some.inj (sourceP515L1618S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0007.rowP515L1618S1O0 p w inside
  · subst k
    have same : P515L1618S3O0.box = b := Option.some.inj (sourceP515L1618S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0007.rowP515L1618S3O0 p w inside
  · subst k
    have same : P515L1622S25O0.box = b := Option.some.inj (sourceP515L1622S25O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0007.rowP515L1622S25O0 p w inside
  · subst k
    have same : P515L1623S25O0.box = b := Option.some.inj (sourceP515L1623S25O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0007.rowP515L1623S25O0 p w inside
  · subst k
    have same : P515L1623S27O0.box = b := Option.some.inj (sourceP515L1623S27O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0007.rowP515L1623S27O0 p w inside
  · subst k
    have same : P515L1623S30O0.box = b := Option.some.inj (sourceP515L1623S30O0.symm.trans found)
    subst b
    exact AppliedLinksPart0515Block0007.rowP515L1623S30O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0515Block0007
