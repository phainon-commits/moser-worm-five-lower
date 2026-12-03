import Cloud.Route.Crop.AppliedLinksPart0113Block0010
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0113Block0010
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((113,1083,4,0),P113L1083S4O0.box),((113,1083,5,0),P113L1083S5O0.box),((113,1083,6,0),P113L1083S6O0.box),((113,1083,7,0),P113L1083S7O0.box),((113,1083,8,0),P113L1083S8O0.box),((113,1083,9,0),P113L1083S9O0.box),((113,1083,10,0),P113L1083S10O0.box),((113,1083,11,0),P113L1083S11O0.box),((113,1083,12,0),P113L1083S12O0.box),((113,1083,13,0),P113L1083S13O0.box),((113,1083,14,0),P113L1083S14O0.box),((113,1083,15,0),P113L1083S15O0.box),((113,1083,16,0),P113L1083S16O0.box),((113,1084,0,0),P113L1084S0O0.box),((113,1084,1,0),P113L1084S1O0.box),((113,1084,2,0),P113L1084S2O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP113L1083S4O0 : source (113,1083,4,0) = some P113L1083S4O0.box := by decide +kernel
theorem sourceP113L1083S5O0 : source (113,1083,5,0) = some P113L1083S5O0.box := by decide +kernel
theorem sourceP113L1083S6O0 : source (113,1083,6,0) = some P113L1083S6O0.box := by decide +kernel
theorem sourceP113L1083S7O0 : source (113,1083,7,0) = some P113L1083S7O0.box := by decide +kernel
theorem sourceP113L1083S8O0 : source (113,1083,8,0) = some P113L1083S8O0.box := by decide +kernel
theorem sourceP113L1083S9O0 : source (113,1083,9,0) = some P113L1083S9O0.box := by decide +kernel
theorem sourceP113L1083S10O0 : source (113,1083,10,0) = some P113L1083S10O0.box := by decide +kernel
theorem sourceP113L1083S11O0 : source (113,1083,11,0) = some P113L1083S11O0.box := by decide +kernel
theorem sourceP113L1083S12O0 : source (113,1083,12,0) = some P113L1083S12O0.box := by decide +kernel
theorem sourceP113L1083S13O0 : source (113,1083,13,0) = some P113L1083S13O0.box := by decide +kernel
theorem sourceP113L1083S14O0 : source (113,1083,14,0) = some P113L1083S14O0.box := by decide +kernel
theorem sourceP113L1083S15O0 : source (113,1083,15,0) = some P113L1083S15O0.box := by decide +kernel
theorem sourceP113L1083S16O0 : source (113,1083,16,0) = some P113L1083S16O0.box := by decide +kernel
theorem sourceP113L1084S0O0 : source (113,1084,0,0) = some P113L1084S0O0.box := by decide +kernel
theorem sourceP113L1084S1O0 : source (113,1084,1,0) = some P113L1084S1O0.box := by decide +kernel
theorem sourceP113L1084S2O0 : source (113,1084,2,0) = some P113L1084S2O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (113,1083,4,0) ∨ k = (113,1083,5,0) ∨ k = (113,1083,6,0) ∨ k = (113,1083,7,0) ∨ k = (113,1083,8,0) ∨ k = (113,1083,9,0) ∨ k = (113,1083,10,0) ∨ k = (113,1083,11,0) ∨ k = (113,1083,12,0) ∨ k = (113,1083,13,0) ∨ k = (113,1083,14,0) ∨ k = (113,1083,15,0) ∨ k = (113,1083,16,0) ∨ k = (113,1084,0,0) ∨ k = (113,1084,1,0) ∨ k = (113,1084,2,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0113.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P113L1083S4O0.box = b := Option.some.inj (sourceP113L1083S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0010.rowP113L1083S4O0 p w inside
  · subst k
    have same : P113L1083S5O0.box = b := Option.some.inj (sourceP113L1083S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0010.rowP113L1083S5O0 p w inside
  · subst k
    have same : P113L1083S6O0.box = b := Option.some.inj (sourceP113L1083S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0010.rowP113L1083S6O0 p w inside
  · subst k
    have same : P113L1083S7O0.box = b := Option.some.inj (sourceP113L1083S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0010.rowP113L1083S7O0 p w inside
  · subst k
    have same : P113L1083S8O0.box = b := Option.some.inj (sourceP113L1083S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0010.rowP113L1083S8O0 p w inside
  · subst k
    have same : P113L1083S9O0.box = b := Option.some.inj (sourceP113L1083S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0010.rowP113L1083S9O0 p w inside
  · subst k
    have same : P113L1083S10O0.box = b := Option.some.inj (sourceP113L1083S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0010.rowP113L1083S10O0 p w inside
  · subst k
    have same : P113L1083S11O0.box = b := Option.some.inj (sourceP113L1083S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0010.rowP113L1083S11O0 p w inside
  · subst k
    have same : P113L1083S12O0.box = b := Option.some.inj (sourceP113L1083S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0010.rowP113L1083S12O0 p w inside
  · subst k
    have same : P113L1083S13O0.box = b := Option.some.inj (sourceP113L1083S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0010.rowP113L1083S13O0 p w inside
  · subst k
    have same : P113L1083S14O0.box = b := Option.some.inj (sourceP113L1083S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0010.rowP113L1083S14O0 p w inside
  · subst k
    have same : P113L1083S15O0.box = b := Option.some.inj (sourceP113L1083S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0010.rowP113L1083S15O0 p w inside
  · subst k
    have same : P113L1083S16O0.box = b := Option.some.inj (sourceP113L1083S16O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0010.rowP113L1083S16O0 p w inside
  · subst k
    have same : P113L1084S0O0.box = b := Option.some.inj (sourceP113L1084S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0010.rowP113L1084S0O0 p w inside
  · subst k
    have same : P113L1084S1O0.box = b := Option.some.inj (sourceP113L1084S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0010.rowP113L1084S1O0 p w inside
  · subst k
    have same : P113L1084S2O0.box = b := Option.some.inj (sourceP113L1084S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0010.rowP113L1084S2O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0113Block0010
