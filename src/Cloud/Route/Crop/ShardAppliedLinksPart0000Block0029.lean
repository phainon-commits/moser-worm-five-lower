import Cloud.Route.Crop.AppliedLinksPart0000Block0029
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0000Block0029
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((0,10140,1,0),P0L10140S1O0.box),((0,10140,2,0),P0L10140S2O0.box),((0,10140,3,0),P0L10140S3O0.box),((0,10140,4,0),P0L10140S4O0.box),((0,10140,5,0),P0L10140S5O0.box),((0,10140,6,0),P0L10140S6O0.box),((0,10140,7,0),P0L10140S7O0.box),((0,10152,0,0),P0L10152S0O0.box),((0,10152,1,0),P0L10152S1O0.box),((0,10172,0,0),P0L10172S0O0.box),((0,10172,1,0),P0L10172S1O0.box),((0,10172,2,0),P0L10172S2O0.box),((0,10172,3,0),P0L10172S3O0.box),((0,10172,4,0),P0L10172S4O0.box),((0,10172,5,0),P0L10172S5O0.box),((0,10172,6,0),P0L10172S6O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP0L10140S1O0 : source (0,10140,1,0) = some P0L10140S1O0.box := by decide +kernel
theorem sourceP0L10140S2O0 : source (0,10140,2,0) = some P0L10140S2O0.box := by decide +kernel
theorem sourceP0L10140S3O0 : source (0,10140,3,0) = some P0L10140S3O0.box := by decide +kernel
theorem sourceP0L10140S4O0 : source (0,10140,4,0) = some P0L10140S4O0.box := by decide +kernel
theorem sourceP0L10140S5O0 : source (0,10140,5,0) = some P0L10140S5O0.box := by decide +kernel
theorem sourceP0L10140S6O0 : source (0,10140,6,0) = some P0L10140S6O0.box := by decide +kernel
theorem sourceP0L10140S7O0 : source (0,10140,7,0) = some P0L10140S7O0.box := by decide +kernel
theorem sourceP0L10152S0O0 : source (0,10152,0,0) = some P0L10152S0O0.box := by decide +kernel
theorem sourceP0L10152S1O0 : source (0,10152,1,0) = some P0L10152S1O0.box := by decide +kernel
theorem sourceP0L10172S0O0 : source (0,10172,0,0) = some P0L10172S0O0.box := by decide +kernel
theorem sourceP0L10172S1O0 : source (0,10172,1,0) = some P0L10172S1O0.box := by decide +kernel
theorem sourceP0L10172S2O0 : source (0,10172,2,0) = some P0L10172S2O0.box := by decide +kernel
theorem sourceP0L10172S3O0 : source (0,10172,3,0) = some P0L10172S3O0.box := by decide +kernel
theorem sourceP0L10172S4O0 : source (0,10172,4,0) = some P0L10172S4O0.box := by decide +kernel
theorem sourceP0L10172S5O0 : source (0,10172,5,0) = some P0L10172S5O0.box := by decide +kernel
theorem sourceP0L10172S6O0 : source (0,10172,6,0) = some P0L10172S6O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (0,10140,1,0) ∨ k = (0,10140,2,0) ∨ k = (0,10140,3,0) ∨ k = (0,10140,4,0) ∨ k = (0,10140,5,0) ∨ k = (0,10140,6,0) ∨ k = (0,10140,7,0) ∨ k = (0,10152,0,0) ∨ k = (0,10152,1,0) ∨ k = (0,10172,0,0) ∨ k = (0,10172,1,0) ∨ k = (0,10172,2,0) ∨ k = (0,10172,3,0) ∨ k = (0,10172,4,0) ∨ k = (0,10172,5,0) ∨ k = (0,10172,6,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0000.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P0L10140S1O0.box = b := Option.some.inj (sourceP0L10140S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0029.rowP0L10140S1O0 p w inside
  · subst k
    have same : P0L10140S2O0.box = b := Option.some.inj (sourceP0L10140S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0029.rowP0L10140S2O0 p w inside
  · subst k
    have same : P0L10140S3O0.box = b := Option.some.inj (sourceP0L10140S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0029.rowP0L10140S3O0 p w inside
  · subst k
    have same : P0L10140S4O0.box = b := Option.some.inj (sourceP0L10140S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0029.rowP0L10140S4O0 p w inside
  · subst k
    have same : P0L10140S5O0.box = b := Option.some.inj (sourceP0L10140S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0029.rowP0L10140S5O0 p w inside
  · subst k
    have same : P0L10140S6O0.box = b := Option.some.inj (sourceP0L10140S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0029.rowP0L10140S6O0 p w inside
  · subst k
    have same : P0L10140S7O0.box = b := Option.some.inj (sourceP0L10140S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0029.rowP0L10140S7O0 p w inside
  · subst k
    have same : P0L10152S0O0.box = b := Option.some.inj (sourceP0L10152S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0029.rowP0L10152S0O0 p w inside
  · subst k
    have same : P0L10152S1O0.box = b := Option.some.inj (sourceP0L10152S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0029.rowP0L10152S1O0 p w inside
  · subst k
    have same : P0L10172S0O0.box = b := Option.some.inj (sourceP0L10172S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0029.rowP0L10172S0O0 p w inside
  · subst k
    have same : P0L10172S1O0.box = b := Option.some.inj (sourceP0L10172S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0029.rowP0L10172S1O0 p w inside
  · subst k
    have same : P0L10172S2O0.box = b := Option.some.inj (sourceP0L10172S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0029.rowP0L10172S2O0 p w inside
  · subst k
    have same : P0L10172S3O0.box = b := Option.some.inj (sourceP0L10172S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0029.rowP0L10172S3O0 p w inside
  · subst k
    have same : P0L10172S4O0.box = b := Option.some.inj (sourceP0L10172S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0029.rowP0L10172S4O0 p w inside
  · subst k
    have same : P0L10172S5O0.box = b := Option.some.inj (sourceP0L10172S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0029.rowP0L10172S5O0 p w inside
  · subst k
    have same : P0L10172S6O0.box = b := Option.some.inj (sourceP0L10172S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0029.rowP0L10172S6O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0000Block0029
