import Cloud.Route.Crop.AppliedLinksPart0577Block0012
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0577Block0012
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((577,844,4,0),P577L844S4O0.box),((577,844,5,0),P577L844S5O0.box),((577,844,6,0),P577L844S6O0.box),((577,844,7,0),P577L844S7O0.box),((577,844,8,0),P577L844S8O0.box),((577,844,9,0),P577L844S9O0.box),((577,844,10,0),P577L844S10O0.box),((577,844,11,0),P577L844S11O0.box),((577,844,12,0),P577L844S12O0.box),((577,844,13,0),P577L844S13O0.box),((577,844,14,0),P577L844S14O0.box),((577,854,0,0),P577L854S0O0.box),((577,854,1,0),P577L854S1O0.box),((577,855,0,0),P577L855S0O0.box),((577,855,1,0),P577L855S1O0.box),((577,855,2,0),P577L855S2O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP577L844S4O0 : source (577,844,4,0) = some P577L844S4O0.box := by decide +kernel
theorem sourceP577L844S5O0 : source (577,844,5,0) = some P577L844S5O0.box := by decide +kernel
theorem sourceP577L844S6O0 : source (577,844,6,0) = some P577L844S6O0.box := by decide +kernel
theorem sourceP577L844S7O0 : source (577,844,7,0) = some P577L844S7O0.box := by decide +kernel
theorem sourceP577L844S8O0 : source (577,844,8,0) = some P577L844S8O0.box := by decide +kernel
theorem sourceP577L844S9O0 : source (577,844,9,0) = some P577L844S9O0.box := by decide +kernel
theorem sourceP577L844S10O0 : source (577,844,10,0) = some P577L844S10O0.box := by decide +kernel
theorem sourceP577L844S11O0 : source (577,844,11,0) = some P577L844S11O0.box := by decide +kernel
theorem sourceP577L844S12O0 : source (577,844,12,0) = some P577L844S12O0.box := by decide +kernel
theorem sourceP577L844S13O0 : source (577,844,13,0) = some P577L844S13O0.box := by decide +kernel
theorem sourceP577L844S14O0 : source (577,844,14,0) = some P577L844S14O0.box := by decide +kernel
theorem sourceP577L854S0O0 : source (577,854,0,0) = some P577L854S0O0.box := by decide +kernel
theorem sourceP577L854S1O0 : source (577,854,1,0) = some P577L854S1O0.box := by decide +kernel
theorem sourceP577L855S0O0 : source (577,855,0,0) = some P577L855S0O0.box := by decide +kernel
theorem sourceP577L855S1O0 : source (577,855,1,0) = some P577L855S1O0.box := by decide +kernel
theorem sourceP577L855S2O0 : source (577,855,2,0) = some P577L855S2O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (577,844,4,0) ∨ k = (577,844,5,0) ∨ k = (577,844,6,0) ∨ k = (577,844,7,0) ∨ k = (577,844,8,0) ∨ k = (577,844,9,0) ∨ k = (577,844,10,0) ∨ k = (577,844,11,0) ∨ k = (577,844,12,0) ∨ k = (577,844,13,0) ∨ k = (577,844,14,0) ∨ k = (577,854,0,0) ∨ k = (577,854,1,0) ∨ k = (577,855,0,0) ∨ k = (577,855,1,0) ∨ k = (577,855,2,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0577.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P577L844S4O0.box = b := Option.some.inj (sourceP577L844S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0012.rowP577L844S4O0 p w inside
  · subst k
    have same : P577L844S5O0.box = b := Option.some.inj (sourceP577L844S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0012.rowP577L844S5O0 p w inside
  · subst k
    have same : P577L844S6O0.box = b := Option.some.inj (sourceP577L844S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0012.rowP577L844S6O0 p w inside
  · subst k
    have same : P577L844S7O0.box = b := Option.some.inj (sourceP577L844S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0012.rowP577L844S7O0 p w inside
  · subst k
    have same : P577L844S8O0.box = b := Option.some.inj (sourceP577L844S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0012.rowP577L844S8O0 p w inside
  · subst k
    have same : P577L844S9O0.box = b := Option.some.inj (sourceP577L844S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0012.rowP577L844S9O0 p w inside
  · subst k
    have same : P577L844S10O0.box = b := Option.some.inj (sourceP577L844S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0012.rowP577L844S10O0 p w inside
  · subst k
    have same : P577L844S11O0.box = b := Option.some.inj (sourceP577L844S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0012.rowP577L844S11O0 p w inside
  · subst k
    have same : P577L844S12O0.box = b := Option.some.inj (sourceP577L844S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0012.rowP577L844S12O0 p w inside
  · subst k
    have same : P577L844S13O0.box = b := Option.some.inj (sourceP577L844S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0012.rowP577L844S13O0 p w inside
  · subst k
    have same : P577L844S14O0.box = b := Option.some.inj (sourceP577L844S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0012.rowP577L844S14O0 p w inside
  · subst k
    have same : P577L854S0O0.box = b := Option.some.inj (sourceP577L854S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0012.rowP577L854S0O0 p w inside
  · subst k
    have same : P577L854S1O0.box = b := Option.some.inj (sourceP577L854S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0012.rowP577L854S1O0 p w inside
  · subst k
    have same : P577L855S0O0.box = b := Option.some.inj (sourceP577L855S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0012.rowP577L855S0O0 p w inside
  · subst k
    have same : P577L855S1O0.box = b := Option.some.inj (sourceP577L855S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0012.rowP577L855S1O0 p w inside
  · subst k
    have same : P577L855S2O0.box = b := Option.some.inj (sourceP577L855S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0577Block0012.rowP577L855S2O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0577Block0012
