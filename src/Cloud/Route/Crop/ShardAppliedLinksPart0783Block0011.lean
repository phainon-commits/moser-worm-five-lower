import Cloud.Route.Crop.AppliedLinksPart0783Block0011
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0783Block0011
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((783,1630,5,0),P783L1630S5O0.box),((783,1630,6,0),P783L1630S6O0.box),((783,1630,11,0),P783L1630S11O0.box),((783,1630,12,0),P783L1630S12O0.box),((783,1630,13,0),P783L1630S13O0.box),((783,1635,0,0),P783L1635S0O0.box),((783,1635,1,0),P783L1635S1O0.box),((783,1635,4,0),P783L1635S4O0.box),((783,1635,5,0),P783L1635S5O0.box),((783,1653,1,0),P783L1653S1O0.box),((783,1695,0,0),P783L1695S0O0.box),((783,1695,1,0),P783L1695S1O0.box),((783,1695,6,0),P783L1695S6O0.box),((783,1695,7,0),P783L1695S7O0.box),((783,1695,8,0),P783L1695S8O0.box),((783,1695,11,0),P783L1695S11O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP783L1630S5O0 : source (783,1630,5,0) = some P783L1630S5O0.box := by decide +kernel
theorem sourceP783L1630S6O0 : source (783,1630,6,0) = some P783L1630S6O0.box := by decide +kernel
theorem sourceP783L1630S11O0 : source (783,1630,11,0) = some P783L1630S11O0.box := by decide +kernel
theorem sourceP783L1630S12O0 : source (783,1630,12,0) = some P783L1630S12O0.box := by decide +kernel
theorem sourceP783L1630S13O0 : source (783,1630,13,0) = some P783L1630S13O0.box := by decide +kernel
theorem sourceP783L1635S0O0 : source (783,1635,0,0) = some P783L1635S0O0.box := by decide +kernel
theorem sourceP783L1635S1O0 : source (783,1635,1,0) = some P783L1635S1O0.box := by decide +kernel
theorem sourceP783L1635S4O0 : source (783,1635,4,0) = some P783L1635S4O0.box := by decide +kernel
theorem sourceP783L1635S5O0 : source (783,1635,5,0) = some P783L1635S5O0.box := by decide +kernel
theorem sourceP783L1653S1O0 : source (783,1653,1,0) = some P783L1653S1O0.box := by decide +kernel
theorem sourceP783L1695S0O0 : source (783,1695,0,0) = some P783L1695S0O0.box := by decide +kernel
theorem sourceP783L1695S1O0 : source (783,1695,1,0) = some P783L1695S1O0.box := by decide +kernel
theorem sourceP783L1695S6O0 : source (783,1695,6,0) = some P783L1695S6O0.box := by decide +kernel
theorem sourceP783L1695S7O0 : source (783,1695,7,0) = some P783L1695S7O0.box := by decide +kernel
theorem sourceP783L1695S8O0 : source (783,1695,8,0) = some P783L1695S8O0.box := by decide +kernel
theorem sourceP783L1695S11O0 : source (783,1695,11,0) = some P783L1695S11O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (783,1630,5,0) ∨ k = (783,1630,6,0) ∨ k = (783,1630,11,0) ∨ k = (783,1630,12,0) ∨ k = (783,1630,13,0) ∨ k = (783,1635,0,0) ∨ k = (783,1635,1,0) ∨ k = (783,1635,4,0) ∨ k = (783,1635,5,0) ∨ k = (783,1653,1,0) ∨ k = (783,1695,0,0) ∨ k = (783,1695,1,0) ∨ k = (783,1695,6,0) ∨ k = (783,1695,7,0) ∨ k = (783,1695,8,0) ∨ k = (783,1695,11,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0783.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P783L1630S5O0.box = b := Option.some.inj (sourceP783L1630S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0011.rowP783L1630S5O0 p w inside
  · subst k
    have same : P783L1630S6O0.box = b := Option.some.inj (sourceP783L1630S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0011.rowP783L1630S6O0 p w inside
  · subst k
    have same : P783L1630S11O0.box = b := Option.some.inj (sourceP783L1630S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0011.rowP783L1630S11O0 p w inside
  · subst k
    have same : P783L1630S12O0.box = b := Option.some.inj (sourceP783L1630S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0011.rowP783L1630S12O0 p w inside
  · subst k
    have same : P783L1630S13O0.box = b := Option.some.inj (sourceP783L1630S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0011.rowP783L1630S13O0 p w inside
  · subst k
    have same : P783L1635S0O0.box = b := Option.some.inj (sourceP783L1635S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0011.rowP783L1635S0O0 p w inside
  · subst k
    have same : P783L1635S1O0.box = b := Option.some.inj (sourceP783L1635S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0011.rowP783L1635S1O0 p w inside
  · subst k
    have same : P783L1635S4O0.box = b := Option.some.inj (sourceP783L1635S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0011.rowP783L1635S4O0 p w inside
  · subst k
    have same : P783L1635S5O0.box = b := Option.some.inj (sourceP783L1635S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0011.rowP783L1635S5O0 p w inside
  · subst k
    have same : P783L1653S1O0.box = b := Option.some.inj (sourceP783L1653S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0011.rowP783L1653S1O0 p w inside
  · subst k
    have same : P783L1695S0O0.box = b := Option.some.inj (sourceP783L1695S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0011.rowP783L1695S0O0 p w inside
  · subst k
    have same : P783L1695S1O0.box = b := Option.some.inj (sourceP783L1695S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0011.rowP783L1695S1O0 p w inside
  · subst k
    have same : P783L1695S6O0.box = b := Option.some.inj (sourceP783L1695S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0011.rowP783L1695S6O0 p w inside
  · subst k
    have same : P783L1695S7O0.box = b := Option.some.inj (sourceP783L1695S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0011.rowP783L1695S7O0 p w inside
  · subst k
    have same : P783L1695S8O0.box = b := Option.some.inj (sourceP783L1695S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0011.rowP783L1695S8O0 p w inside
  · subst k
    have same : P783L1695S11O0.box = b := Option.some.inj (sourceP783L1695S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0011.rowP783L1695S11O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0783Block0011
