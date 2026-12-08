import Cloud.Route.Crop.AppliedLinksPart0784Block0004
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0784Block0004
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((784,1673,3,0),P784L1673S3O0.box),((784,1673,4,0),P784L1673S4O0.box),((784,1673,5,0),P784L1673S5O0.box),((784,1673,6,0),P784L1673S6O0.box),((784,1673,8,0),P784L1673S8O0.box),((784,1683,0,0),P784L1683S0O0.box),((784,1683,1,0),P784L1683S1O0.box),((784,1683,2,0),P784L1683S2O0.box),((784,1683,3,0),P784L1683S3O0.box),((784,1690,0,0),P784L1690S0O0.box),((784,1690,1,0),P784L1690S1O0.box),((784,1690,2,0),P784L1690S2O0.box),((784,1697,0,0),P784L1697S0O0.box),((784,1705,0,0),P784L1705S0O0.box),((784,1705,1,0),P784L1705S1O0.box),((784,1705,2,0),P784L1705S2O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP784L1673S3O0 : source (784,1673,3,0) = some P784L1673S3O0.box := by decide +kernel
theorem sourceP784L1673S4O0 : source (784,1673,4,0) = some P784L1673S4O0.box := by decide +kernel
theorem sourceP784L1673S5O0 : source (784,1673,5,0) = some P784L1673S5O0.box := by decide +kernel
theorem sourceP784L1673S6O0 : source (784,1673,6,0) = some P784L1673S6O0.box := by decide +kernel
theorem sourceP784L1673S8O0 : source (784,1673,8,0) = some P784L1673S8O0.box := by decide +kernel
theorem sourceP784L1683S0O0 : source (784,1683,0,0) = some P784L1683S0O0.box := by decide +kernel
theorem sourceP784L1683S1O0 : source (784,1683,1,0) = some P784L1683S1O0.box := by decide +kernel
theorem sourceP784L1683S2O0 : source (784,1683,2,0) = some P784L1683S2O0.box := by decide +kernel
theorem sourceP784L1683S3O0 : source (784,1683,3,0) = some P784L1683S3O0.box := by decide +kernel
theorem sourceP784L1690S0O0 : source (784,1690,0,0) = some P784L1690S0O0.box := by decide +kernel
theorem sourceP784L1690S1O0 : source (784,1690,1,0) = some P784L1690S1O0.box := by decide +kernel
theorem sourceP784L1690S2O0 : source (784,1690,2,0) = some P784L1690S2O0.box := by decide +kernel
theorem sourceP784L1697S0O0 : source (784,1697,0,0) = some P784L1697S0O0.box := by decide +kernel
theorem sourceP784L1705S0O0 : source (784,1705,0,0) = some P784L1705S0O0.box := by decide +kernel
theorem sourceP784L1705S1O0 : source (784,1705,1,0) = some P784L1705S1O0.box := by decide +kernel
theorem sourceP784L1705S2O0 : source (784,1705,2,0) = some P784L1705S2O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (784,1673,3,0) ∨ k = (784,1673,4,0) ∨ k = (784,1673,5,0) ∨ k = (784,1673,6,0) ∨ k = (784,1673,8,0) ∨ k = (784,1683,0,0) ∨ k = (784,1683,1,0) ∨ k = (784,1683,2,0) ∨ k = (784,1683,3,0) ∨ k = (784,1690,0,0) ∨ k = (784,1690,1,0) ∨ k = (784,1690,2,0) ∨ k = (784,1697,0,0) ∨ k = (784,1705,0,0) ∨ k = (784,1705,1,0) ∨ k = (784,1705,2,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0784.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P784L1673S3O0.box = b := Option.some.inj (sourceP784L1673S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0004.rowP784L1673S3O0 p w inside
  · subst k
    have same : P784L1673S4O0.box = b := Option.some.inj (sourceP784L1673S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0004.rowP784L1673S4O0 p w inside
  · subst k
    have same : P784L1673S5O0.box = b := Option.some.inj (sourceP784L1673S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0004.rowP784L1673S5O0 p w inside
  · subst k
    have same : P784L1673S6O0.box = b := Option.some.inj (sourceP784L1673S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0004.rowP784L1673S6O0 p w inside
  · subst k
    have same : P784L1673S8O0.box = b := Option.some.inj (sourceP784L1673S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0004.rowP784L1673S8O0 p w inside
  · subst k
    have same : P784L1683S0O0.box = b := Option.some.inj (sourceP784L1683S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0004.rowP784L1683S0O0 p w inside
  · subst k
    have same : P784L1683S1O0.box = b := Option.some.inj (sourceP784L1683S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0004.rowP784L1683S1O0 p w inside
  · subst k
    have same : P784L1683S2O0.box = b := Option.some.inj (sourceP784L1683S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0004.rowP784L1683S2O0 p w inside
  · subst k
    have same : P784L1683S3O0.box = b := Option.some.inj (sourceP784L1683S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0004.rowP784L1683S3O0 p w inside
  · subst k
    have same : P784L1690S0O0.box = b := Option.some.inj (sourceP784L1690S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0004.rowP784L1690S0O0 p w inside
  · subst k
    have same : P784L1690S1O0.box = b := Option.some.inj (sourceP784L1690S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0004.rowP784L1690S1O0 p w inside
  · subst k
    have same : P784L1690S2O0.box = b := Option.some.inj (sourceP784L1690S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0004.rowP784L1690S2O0 p w inside
  · subst k
    have same : P784L1697S0O0.box = b := Option.some.inj (sourceP784L1697S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0004.rowP784L1697S0O0 p w inside
  · subst k
    have same : P784L1705S0O0.box = b := Option.some.inj (sourceP784L1705S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0004.rowP784L1705S0O0 p w inside
  · subst k
    have same : P784L1705S1O0.box = b := Option.some.inj (sourceP784L1705S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0004.rowP784L1705S1O0 p w inside
  · subst k
    have same : P784L1705S2O0.box = b := Option.some.inj (sourceP784L1705S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0004.rowP784L1705S2O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0784Block0004
