import Cloud.Route.Crop.AppliedLinksPart0256Block0001
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0256Block0001
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((256,790,0,0),P256L790S0O0.box),((256,790,1,0),P256L790S1O0.box),((256,790,2,0),P256L790S2O0.box),((256,974,0,0),P256L974S0O0.box),((256,1998,0,0),P256L1998S0O0.box),((256,2008,0,0),P256L2008S0O0.box),((256,2008,1,0),P256L2008S1O0.box),((256,3100,0,0),P256L3100S0O0.box),((256,3100,1,0),P256L3100S1O0.box),((256,3100,4,0),P256L3100S4O0.box),((256,3119,0,0),P256L3119S0O0.box),((256,3119,1,0),P256L3119S1O0.box),((256,3119,2,0),P256L3119S2O0.box),((256,3287,2,0),P256L3287S2O0.box),((256,3287,4,0),P256L3287S4O0.box),((256,3287,5,0),P256L3287S5O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP256L790S0O0 : source (256,790,0,0) = some P256L790S0O0.box := by decide +kernel
theorem sourceP256L790S1O0 : source (256,790,1,0) = some P256L790S1O0.box := by decide +kernel
theorem sourceP256L790S2O0 : source (256,790,2,0) = some P256L790S2O0.box := by decide +kernel
theorem sourceP256L974S0O0 : source (256,974,0,0) = some P256L974S0O0.box := by decide +kernel
theorem sourceP256L1998S0O0 : source (256,1998,0,0) = some P256L1998S0O0.box := by decide +kernel
theorem sourceP256L2008S0O0 : source (256,2008,0,0) = some P256L2008S0O0.box := by decide +kernel
theorem sourceP256L2008S1O0 : source (256,2008,1,0) = some P256L2008S1O0.box := by decide +kernel
theorem sourceP256L3100S0O0 : source (256,3100,0,0) = some P256L3100S0O0.box := by decide +kernel
theorem sourceP256L3100S1O0 : source (256,3100,1,0) = some P256L3100S1O0.box := by decide +kernel
theorem sourceP256L3100S4O0 : source (256,3100,4,0) = some P256L3100S4O0.box := by decide +kernel
theorem sourceP256L3119S0O0 : source (256,3119,0,0) = some P256L3119S0O0.box := by decide +kernel
theorem sourceP256L3119S1O0 : source (256,3119,1,0) = some P256L3119S1O0.box := by decide +kernel
theorem sourceP256L3119S2O0 : source (256,3119,2,0) = some P256L3119S2O0.box := by decide +kernel
theorem sourceP256L3287S2O0 : source (256,3287,2,0) = some P256L3287S2O0.box := by decide +kernel
theorem sourceP256L3287S4O0 : source (256,3287,4,0) = some P256L3287S4O0.box := by decide +kernel
theorem sourceP256L3287S5O0 : source (256,3287,5,0) = some P256L3287S5O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (256,790,0,0) ∨ k = (256,790,1,0) ∨ k = (256,790,2,0) ∨ k = (256,974,0,0) ∨ k = (256,1998,0,0) ∨ k = (256,2008,0,0) ∨ k = (256,2008,1,0) ∨ k = (256,3100,0,0) ∨ k = (256,3100,1,0) ∨ k = (256,3100,4,0) ∨ k = (256,3119,0,0) ∨ k = (256,3119,1,0) ∨ k = (256,3119,2,0) ∨ k = (256,3287,2,0) ∨ k = (256,3287,4,0) ∨ k = (256,3287,5,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0256.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P256L790S0O0.box = b := Option.some.inj (sourceP256L790S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0001.rowP256L790S0O0 p w inside
  · subst k
    have same : P256L790S1O0.box = b := Option.some.inj (sourceP256L790S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0001.rowP256L790S1O0 p w inside
  · subst k
    have same : P256L790S2O0.box = b := Option.some.inj (sourceP256L790S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0001.rowP256L790S2O0 p w inside
  · subst k
    have same : P256L974S0O0.box = b := Option.some.inj (sourceP256L974S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0001.rowP256L974S0O0 p w inside
  · subst k
    have same : P256L1998S0O0.box = b := Option.some.inj (sourceP256L1998S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0001.rowP256L1998S0O0 p w inside
  · subst k
    have same : P256L2008S0O0.box = b := Option.some.inj (sourceP256L2008S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0001.rowP256L2008S0O0 p w inside
  · subst k
    have same : P256L2008S1O0.box = b := Option.some.inj (sourceP256L2008S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0001.rowP256L2008S1O0 p w inside
  · subst k
    have same : P256L3100S0O0.box = b := Option.some.inj (sourceP256L3100S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0001.rowP256L3100S0O0 p w inside
  · subst k
    have same : P256L3100S1O0.box = b := Option.some.inj (sourceP256L3100S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0001.rowP256L3100S1O0 p w inside
  · subst k
    have same : P256L3100S4O0.box = b := Option.some.inj (sourceP256L3100S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0001.rowP256L3100S4O0 p w inside
  · subst k
    have same : P256L3119S0O0.box = b := Option.some.inj (sourceP256L3119S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0001.rowP256L3119S0O0 p w inside
  · subst k
    have same : P256L3119S1O0.box = b := Option.some.inj (sourceP256L3119S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0001.rowP256L3119S1O0 p w inside
  · subst k
    have same : P256L3119S2O0.box = b := Option.some.inj (sourceP256L3119S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0001.rowP256L3119S2O0 p w inside
  · subst k
    have same : P256L3287S2O0.box = b := Option.some.inj (sourceP256L3287S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0001.rowP256L3287S2O0 p w inside
  · subst k
    have same : P256L3287S4O0.box = b := Option.some.inj (sourceP256L3287S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0001.rowP256L3287S4O0 p w inside
  · subst k
    have same : P256L3287S5O0.box = b := Option.some.inj (sourceP256L3287S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0001.rowP256L3287S5O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0256Block0001
