import Cloud.Route.Crop.AppliedLinksPart0784Block0003
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0784Block0003
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((784,1596,1,0),P784L1596S1O0.box),((784,1596,2,0),P784L1596S2O0.box),((784,1607,0,0),P784L1607S0O0.box),((784,1607,1,0),P784L1607S1O0.box),((784,1607,2,0),P784L1607S2O0.box),((784,1619,2,0),P784L1619S2O0.box),((784,1637,3,0),P784L1637S3O0.box),((784,1637,4,0),P784L1637S4O0.box),((784,1637,5,0),P784L1637S5O0.box),((784,1637,6,0),P784L1637S6O0.box),((784,1637,7,0),P784L1637S7O0.box),((784,1655,0,0),P784L1655S0O0.box),((784,1655,1,0),P784L1655S1O0.box),((784,1673,0,0),P784L1673S0O0.box),((784,1673,1,0),P784L1673S1O0.box),((784,1673,2,0),P784L1673S2O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP784L1596S1O0 : source (784,1596,1,0) = some P784L1596S1O0.box := by decide +kernel
theorem sourceP784L1596S2O0 : source (784,1596,2,0) = some P784L1596S2O0.box := by decide +kernel
theorem sourceP784L1607S0O0 : source (784,1607,0,0) = some P784L1607S0O0.box := by decide +kernel
theorem sourceP784L1607S1O0 : source (784,1607,1,0) = some P784L1607S1O0.box := by decide +kernel
theorem sourceP784L1607S2O0 : source (784,1607,2,0) = some P784L1607S2O0.box := by decide +kernel
theorem sourceP784L1619S2O0 : source (784,1619,2,0) = some P784L1619S2O0.box := by decide +kernel
theorem sourceP784L1637S3O0 : source (784,1637,3,0) = some P784L1637S3O0.box := by decide +kernel
theorem sourceP784L1637S4O0 : source (784,1637,4,0) = some P784L1637S4O0.box := by decide +kernel
theorem sourceP784L1637S5O0 : source (784,1637,5,0) = some P784L1637S5O0.box := by decide +kernel
theorem sourceP784L1637S6O0 : source (784,1637,6,0) = some P784L1637S6O0.box := by decide +kernel
theorem sourceP784L1637S7O0 : source (784,1637,7,0) = some P784L1637S7O0.box := by decide +kernel
theorem sourceP784L1655S0O0 : source (784,1655,0,0) = some P784L1655S0O0.box := by decide +kernel
theorem sourceP784L1655S1O0 : source (784,1655,1,0) = some P784L1655S1O0.box := by decide +kernel
theorem sourceP784L1673S0O0 : source (784,1673,0,0) = some P784L1673S0O0.box := by decide +kernel
theorem sourceP784L1673S1O0 : source (784,1673,1,0) = some P784L1673S1O0.box := by decide +kernel
theorem sourceP784L1673S2O0 : source (784,1673,2,0) = some P784L1673S2O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (784,1596,1,0) ∨ k = (784,1596,2,0) ∨ k = (784,1607,0,0) ∨ k = (784,1607,1,0) ∨ k = (784,1607,2,0) ∨ k = (784,1619,2,0) ∨ k = (784,1637,3,0) ∨ k = (784,1637,4,0) ∨ k = (784,1637,5,0) ∨ k = (784,1637,6,0) ∨ k = (784,1637,7,0) ∨ k = (784,1655,0,0) ∨ k = (784,1655,1,0) ∨ k = (784,1673,0,0) ∨ k = (784,1673,1,0) ∨ k = (784,1673,2,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0784.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P784L1596S1O0.box = b := Option.some.inj (sourceP784L1596S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0003.rowP784L1596S1O0 p w inside
  · subst k
    have same : P784L1596S2O0.box = b := Option.some.inj (sourceP784L1596S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0003.rowP784L1596S2O0 p w inside
  · subst k
    have same : P784L1607S0O0.box = b := Option.some.inj (sourceP784L1607S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0003.rowP784L1607S0O0 p w inside
  · subst k
    have same : P784L1607S1O0.box = b := Option.some.inj (sourceP784L1607S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0003.rowP784L1607S1O0 p w inside
  · subst k
    have same : P784L1607S2O0.box = b := Option.some.inj (sourceP784L1607S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0003.rowP784L1607S2O0 p w inside
  · subst k
    have same : P784L1619S2O0.box = b := Option.some.inj (sourceP784L1619S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0003.rowP784L1619S2O0 p w inside
  · subst k
    have same : P784L1637S3O0.box = b := Option.some.inj (sourceP784L1637S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0003.rowP784L1637S3O0 p w inside
  · subst k
    have same : P784L1637S4O0.box = b := Option.some.inj (sourceP784L1637S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0003.rowP784L1637S4O0 p w inside
  · subst k
    have same : P784L1637S5O0.box = b := Option.some.inj (sourceP784L1637S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0003.rowP784L1637S5O0 p w inside
  · subst k
    have same : P784L1637S6O0.box = b := Option.some.inj (sourceP784L1637S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0003.rowP784L1637S6O0 p w inside
  · subst k
    have same : P784L1637S7O0.box = b := Option.some.inj (sourceP784L1637S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0003.rowP784L1637S7O0 p w inside
  · subst k
    have same : P784L1655S0O0.box = b := Option.some.inj (sourceP784L1655S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0003.rowP784L1655S0O0 p w inside
  · subst k
    have same : P784L1655S1O0.box = b := Option.some.inj (sourceP784L1655S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0003.rowP784L1655S1O0 p w inside
  · subst k
    have same : P784L1673S0O0.box = b := Option.some.inj (sourceP784L1673S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0003.rowP784L1673S0O0 p w inside
  · subst k
    have same : P784L1673S1O0.box = b := Option.some.inj (sourceP784L1673S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0003.rowP784L1673S1O0 p w inside
  · subst k
    have same : P784L1673S2O0.box = b := Option.some.inj (sourceP784L1673S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0003.rowP784L1673S2O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0784Block0003
