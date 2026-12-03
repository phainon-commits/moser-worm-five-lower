import Cloud.Route.Crop.AppliedLinksPart0260Block0000
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0260Block0000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((260,303,0,0),P260L303S0O0.box),((260,303,5,0),P260L303S5O0.box),((260,303,6,0),P260L303S6O0.box),((260,303,8,0),P260L303S8O0.box),((260,303,9,0),P260L303S9O0.box),((260,303,10,0),P260L303S10O0.box),((260,303,13,0),P260L303S13O0.box),((260,306,0,0),P260L306S0O0.box),((260,306,8,0),P260L306S8O0.box),((260,306,10,0),P260L306S10O0.box),((260,306,12,0),P260L306S12O0.box),((260,306,13,0),P260L306S13O0.box),((260,306,14,0),P260L306S14O0.box),((260,306,15,0),P260L306S15O0.box),((260,306,17,0),P260L306S17O0.box),((260,333,2,0),P260L333S2O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP260L303S0O0 : source (260,303,0,0) = some P260L303S0O0.box := by decide +kernel
theorem sourceP260L303S5O0 : source (260,303,5,0) = some P260L303S5O0.box := by decide +kernel
theorem sourceP260L303S6O0 : source (260,303,6,0) = some P260L303S6O0.box := by decide +kernel
theorem sourceP260L303S8O0 : source (260,303,8,0) = some P260L303S8O0.box := by decide +kernel
theorem sourceP260L303S9O0 : source (260,303,9,0) = some P260L303S9O0.box := by decide +kernel
theorem sourceP260L303S10O0 : source (260,303,10,0) = some P260L303S10O0.box := by decide +kernel
theorem sourceP260L303S13O0 : source (260,303,13,0) = some P260L303S13O0.box := by decide +kernel
theorem sourceP260L306S0O0 : source (260,306,0,0) = some P260L306S0O0.box := by decide +kernel
theorem sourceP260L306S8O0 : source (260,306,8,0) = some P260L306S8O0.box := by decide +kernel
theorem sourceP260L306S10O0 : source (260,306,10,0) = some P260L306S10O0.box := by decide +kernel
theorem sourceP260L306S12O0 : source (260,306,12,0) = some P260L306S12O0.box := by decide +kernel
theorem sourceP260L306S13O0 : source (260,306,13,0) = some P260L306S13O0.box := by decide +kernel
theorem sourceP260L306S14O0 : source (260,306,14,0) = some P260L306S14O0.box := by decide +kernel
theorem sourceP260L306S15O0 : source (260,306,15,0) = some P260L306S15O0.box := by decide +kernel
theorem sourceP260L306S17O0 : source (260,306,17,0) = some P260L306S17O0.box := by decide +kernel
theorem sourceP260L333S2O0 : source (260,333,2,0) = some P260L333S2O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (260,303,0,0) ∨ k = (260,303,5,0) ∨ k = (260,303,6,0) ∨ k = (260,303,8,0) ∨ k = (260,303,9,0) ∨ k = (260,303,10,0) ∨ k = (260,303,13,0) ∨ k = (260,306,0,0) ∨ k = (260,306,8,0) ∨ k = (260,306,10,0) ∨ k = (260,306,12,0) ∨ k = (260,306,13,0) ∨ k = (260,306,14,0) ∨ k = (260,306,15,0) ∨ k = (260,306,17,0) ∨ k = (260,333,2,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0260.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P260L303S0O0.box = b := Option.some.inj (sourceP260L303S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0260Block0000.rowP260L303S0O0 p w inside
  · subst k
    have same : P260L303S5O0.box = b := Option.some.inj (sourceP260L303S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0260Block0000.rowP260L303S5O0 p w inside
  · subst k
    have same : P260L303S6O0.box = b := Option.some.inj (sourceP260L303S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0260Block0000.rowP260L303S6O0 p w inside
  · subst k
    have same : P260L303S8O0.box = b := Option.some.inj (sourceP260L303S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0260Block0000.rowP260L303S8O0 p w inside
  · subst k
    have same : P260L303S9O0.box = b := Option.some.inj (sourceP260L303S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0260Block0000.rowP260L303S9O0 p w inside
  · subst k
    have same : P260L303S10O0.box = b := Option.some.inj (sourceP260L303S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0260Block0000.rowP260L303S10O0 p w inside
  · subst k
    have same : P260L303S13O0.box = b := Option.some.inj (sourceP260L303S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0260Block0000.rowP260L303S13O0 p w inside
  · subst k
    have same : P260L306S0O0.box = b := Option.some.inj (sourceP260L306S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0260Block0000.rowP260L306S0O0 p w inside
  · subst k
    have same : P260L306S8O0.box = b := Option.some.inj (sourceP260L306S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0260Block0000.rowP260L306S8O0 p w inside
  · subst k
    have same : P260L306S10O0.box = b := Option.some.inj (sourceP260L306S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0260Block0000.rowP260L306S10O0 p w inside
  · subst k
    have same : P260L306S12O0.box = b := Option.some.inj (sourceP260L306S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0260Block0000.rowP260L306S12O0 p w inside
  · subst k
    have same : P260L306S13O0.box = b := Option.some.inj (sourceP260L306S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0260Block0000.rowP260L306S13O0 p w inside
  · subst k
    have same : P260L306S14O0.box = b := Option.some.inj (sourceP260L306S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0260Block0000.rowP260L306S14O0 p w inside
  · subst k
    have same : P260L306S15O0.box = b := Option.some.inj (sourceP260L306S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0260Block0000.rowP260L306S15O0 p w inside
  · subst k
    have same : P260L306S17O0.box = b := Option.some.inj (sourceP260L306S17O0.symm.trans found)
    subst b
    exact AppliedLinksPart0260Block0000.rowP260L306S17O0 p w inside
  · subst k
    have same : P260L333S2O0.box = b := Option.some.inj (sourceP260L333S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0260Block0000.rowP260L333S2O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0260Block0000
