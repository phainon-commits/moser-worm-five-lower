import Cloud.Route.Crop.AppliedLinksPart0783Block0013
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0783Block0013
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((783,1722,0,0),P783L1722S0O0.box),((783,1722,1,0),P783L1722S1O0.box),((783,1722,6,0),P783L1722S6O0.box),((783,1722,7,0),P783L1722S7O0.box),((783,1722,14,0),P783L1722S14O0.box),((783,1722,15,0),P783L1722S15O0.box),((783,1760,0,0),P783L1760S0O0.box),((783,1760,1,0),P783L1760S1O0.box),((783,1767,0,0),P783L1767S0O0.box),((783,1767,1,0),P783L1767S1O0.box),((783,1774,0,0),P783L1774S0O0.box),((783,1776,0,0),P783L1776S0O0.box),((783,1779,0,0),P783L1779S0O0.box),((783,1779,1,0),P783L1779S1O0.box),((783,1779,2,0),P783L1779S2O0.box),((783,1780,0,0),P783L1780S0O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP783L1722S0O0 : source (783,1722,0,0) = some P783L1722S0O0.box := by decide +kernel
theorem sourceP783L1722S1O0 : source (783,1722,1,0) = some P783L1722S1O0.box := by decide +kernel
theorem sourceP783L1722S6O0 : source (783,1722,6,0) = some P783L1722S6O0.box := by decide +kernel
theorem sourceP783L1722S7O0 : source (783,1722,7,0) = some P783L1722S7O0.box := by decide +kernel
theorem sourceP783L1722S14O0 : source (783,1722,14,0) = some P783L1722S14O0.box := by decide +kernel
theorem sourceP783L1722S15O0 : source (783,1722,15,0) = some P783L1722S15O0.box := by decide +kernel
theorem sourceP783L1760S0O0 : source (783,1760,0,0) = some P783L1760S0O0.box := by decide +kernel
theorem sourceP783L1760S1O0 : source (783,1760,1,0) = some P783L1760S1O0.box := by decide +kernel
theorem sourceP783L1767S0O0 : source (783,1767,0,0) = some P783L1767S0O0.box := by decide +kernel
theorem sourceP783L1767S1O0 : source (783,1767,1,0) = some P783L1767S1O0.box := by decide +kernel
theorem sourceP783L1774S0O0 : source (783,1774,0,0) = some P783L1774S0O0.box := by decide +kernel
theorem sourceP783L1776S0O0 : source (783,1776,0,0) = some P783L1776S0O0.box := by decide +kernel
theorem sourceP783L1779S0O0 : source (783,1779,0,0) = some P783L1779S0O0.box := by decide +kernel
theorem sourceP783L1779S1O0 : source (783,1779,1,0) = some P783L1779S1O0.box := by decide +kernel
theorem sourceP783L1779S2O0 : source (783,1779,2,0) = some P783L1779S2O0.box := by decide +kernel
theorem sourceP783L1780S0O0 : source (783,1780,0,0) = some P783L1780S0O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (783,1722,0,0) ∨ k = (783,1722,1,0) ∨ k = (783,1722,6,0) ∨ k = (783,1722,7,0) ∨ k = (783,1722,14,0) ∨ k = (783,1722,15,0) ∨ k = (783,1760,0,0) ∨ k = (783,1760,1,0) ∨ k = (783,1767,0,0) ∨ k = (783,1767,1,0) ∨ k = (783,1774,0,0) ∨ k = (783,1776,0,0) ∨ k = (783,1779,0,0) ∨ k = (783,1779,1,0) ∨ k = (783,1779,2,0) ∨ k = (783,1780,0,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0783.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P783L1722S0O0.box = b := Option.some.inj (sourceP783L1722S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0013.rowP783L1722S0O0 p w inside
  · subst k
    have same : P783L1722S1O0.box = b := Option.some.inj (sourceP783L1722S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0013.rowP783L1722S1O0 p w inside
  · subst k
    have same : P783L1722S6O0.box = b := Option.some.inj (sourceP783L1722S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0013.rowP783L1722S6O0 p w inside
  · subst k
    have same : P783L1722S7O0.box = b := Option.some.inj (sourceP783L1722S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0013.rowP783L1722S7O0 p w inside
  · subst k
    have same : P783L1722S14O0.box = b := Option.some.inj (sourceP783L1722S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0013.rowP783L1722S14O0 p w inside
  · subst k
    have same : P783L1722S15O0.box = b := Option.some.inj (sourceP783L1722S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0013.rowP783L1722S15O0 p w inside
  · subst k
    have same : P783L1760S0O0.box = b := Option.some.inj (sourceP783L1760S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0013.rowP783L1760S0O0 p w inside
  · subst k
    have same : P783L1760S1O0.box = b := Option.some.inj (sourceP783L1760S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0013.rowP783L1760S1O0 p w inside
  · subst k
    have same : P783L1767S0O0.box = b := Option.some.inj (sourceP783L1767S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0013.rowP783L1767S0O0 p w inside
  · subst k
    have same : P783L1767S1O0.box = b := Option.some.inj (sourceP783L1767S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0013.rowP783L1767S1O0 p w inside
  · subst k
    have same : P783L1774S0O0.box = b := Option.some.inj (sourceP783L1774S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0013.rowP783L1774S0O0 p w inside
  · subst k
    have same : P783L1776S0O0.box = b := Option.some.inj (sourceP783L1776S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0013.rowP783L1776S0O0 p w inside
  · subst k
    have same : P783L1779S0O0.box = b := Option.some.inj (sourceP783L1779S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0013.rowP783L1779S0O0 p w inside
  · subst k
    have same : P783L1779S1O0.box = b := Option.some.inj (sourceP783L1779S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0013.rowP783L1779S1O0 p w inside
  · subst k
    have same : P783L1779S2O0.box = b := Option.some.inj (sourceP783L1779S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0013.rowP783L1779S2O0 p w inside
  · subst k
    have same : P783L1780S0O0.box = b := Option.some.inj (sourceP783L1780S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0013.rowP783L1780S0O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0783Block0013
