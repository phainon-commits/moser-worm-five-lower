import Cloud.Route.Crop.AppliedLinksPart0000Block0032
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0000Block0032
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((0,11102,6,0),P0L11102S6O0.box),((0,11102,7,0),P0L11102S7O0.box),((0,11102,8,0),P0L11102S8O0.box),((0,11102,9,0),P0L11102S9O0.box),((0,11102,10,0),P0L11102S10O0.box),((0,11102,11,0),P0L11102S11O0.box),((0,11102,12,0),P0L11102S12O0.box),((0,11102,13,0),P0L11102S13O0.box),((0,11122,0,0),P0L11122S0O0.box),((0,11122,1,0),P0L11122S1O0.box),((0,11122,2,0),P0L11122S2O0.box),((0,11235,0,0),P0L11235S0O0.box),((0,11235,1,0),P0L11235S1O0.box),((0,11235,7,0),P0L11235S7O0.box),((0,11235,8,0),P0L11235S8O0.box),((0,11235,9,0),P0L11235S9O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP0L11102S6O0 : source (0,11102,6,0) = some P0L11102S6O0.box := by decide +kernel
theorem sourceP0L11102S7O0 : source (0,11102,7,0) = some P0L11102S7O0.box := by decide +kernel
theorem sourceP0L11102S8O0 : source (0,11102,8,0) = some P0L11102S8O0.box := by decide +kernel
theorem sourceP0L11102S9O0 : source (0,11102,9,0) = some P0L11102S9O0.box := by decide +kernel
theorem sourceP0L11102S10O0 : source (0,11102,10,0) = some P0L11102S10O0.box := by decide +kernel
theorem sourceP0L11102S11O0 : source (0,11102,11,0) = some P0L11102S11O0.box := by decide +kernel
theorem sourceP0L11102S12O0 : source (0,11102,12,0) = some P0L11102S12O0.box := by decide +kernel
theorem sourceP0L11102S13O0 : source (0,11102,13,0) = some P0L11102S13O0.box := by decide +kernel
theorem sourceP0L11122S0O0 : source (0,11122,0,0) = some P0L11122S0O0.box := by decide +kernel
theorem sourceP0L11122S1O0 : source (0,11122,1,0) = some P0L11122S1O0.box := by decide +kernel
theorem sourceP0L11122S2O0 : source (0,11122,2,0) = some P0L11122S2O0.box := by decide +kernel
theorem sourceP0L11235S0O0 : source (0,11235,0,0) = some P0L11235S0O0.box := by decide +kernel
theorem sourceP0L11235S1O0 : source (0,11235,1,0) = some P0L11235S1O0.box := by decide +kernel
theorem sourceP0L11235S7O0 : source (0,11235,7,0) = some P0L11235S7O0.box := by decide +kernel
theorem sourceP0L11235S8O0 : source (0,11235,8,0) = some P0L11235S8O0.box := by decide +kernel
theorem sourceP0L11235S9O0 : source (0,11235,9,0) = some P0L11235S9O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (0,11102,6,0) ∨ k = (0,11102,7,0) ∨ k = (0,11102,8,0) ∨ k = (0,11102,9,0) ∨ k = (0,11102,10,0) ∨ k = (0,11102,11,0) ∨ k = (0,11102,12,0) ∨ k = (0,11102,13,0) ∨ k = (0,11122,0,0) ∨ k = (0,11122,1,0) ∨ k = (0,11122,2,0) ∨ k = (0,11235,0,0) ∨ k = (0,11235,1,0) ∨ k = (0,11235,7,0) ∨ k = (0,11235,8,0) ∨ k = (0,11235,9,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0000.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P0L11102S6O0.box = b := Option.some.inj (sourceP0L11102S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0032.rowP0L11102S6O0 p w inside
  · subst k
    have same : P0L11102S7O0.box = b := Option.some.inj (sourceP0L11102S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0032.rowP0L11102S7O0 p w inside
  · subst k
    have same : P0L11102S8O0.box = b := Option.some.inj (sourceP0L11102S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0032.rowP0L11102S8O0 p w inside
  · subst k
    have same : P0L11102S9O0.box = b := Option.some.inj (sourceP0L11102S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0032.rowP0L11102S9O0 p w inside
  · subst k
    have same : P0L11102S10O0.box = b := Option.some.inj (sourceP0L11102S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0032.rowP0L11102S10O0 p w inside
  · subst k
    have same : P0L11102S11O0.box = b := Option.some.inj (sourceP0L11102S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0032.rowP0L11102S11O0 p w inside
  · subst k
    have same : P0L11102S12O0.box = b := Option.some.inj (sourceP0L11102S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0032.rowP0L11102S12O0 p w inside
  · subst k
    have same : P0L11102S13O0.box = b := Option.some.inj (sourceP0L11102S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0032.rowP0L11102S13O0 p w inside
  · subst k
    have same : P0L11122S0O0.box = b := Option.some.inj (sourceP0L11122S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0032.rowP0L11122S0O0 p w inside
  · subst k
    have same : P0L11122S1O0.box = b := Option.some.inj (sourceP0L11122S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0032.rowP0L11122S1O0 p w inside
  · subst k
    have same : P0L11122S2O0.box = b := Option.some.inj (sourceP0L11122S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0032.rowP0L11122S2O0 p w inside
  · subst k
    have same : P0L11235S0O0.box = b := Option.some.inj (sourceP0L11235S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0032.rowP0L11235S0O0 p w inside
  · subst k
    have same : P0L11235S1O0.box = b := Option.some.inj (sourceP0L11235S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0032.rowP0L11235S1O0 p w inside
  · subst k
    have same : P0L11235S7O0.box = b := Option.some.inj (sourceP0L11235S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0032.rowP0L11235S7O0 p w inside
  · subst k
    have same : P0L11235S8O0.box = b := Option.some.inj (sourceP0L11235S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0032.rowP0L11235S8O0 p w inside
  · subst k
    have same : P0L11235S9O0.box = b := Option.some.inj (sourceP0L11235S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0032.rowP0L11235S9O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0000Block0032
