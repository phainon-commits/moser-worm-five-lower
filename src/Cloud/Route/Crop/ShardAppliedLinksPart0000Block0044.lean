import Cloud.Route.Crop.AppliedLinksPart0000Block0044
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0000Block0044
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((0,11836,5,0),P0L11836S5O0.box),((0,11836,6,0),P0L11836S6O0.box),((0,11836,7,0),P0L11836S7O0.box),((0,11836,8,0),P0L11836S8O0.box),((0,11836,9,0),P0L11836S9O0.box),((0,11836,10,0),P0L11836S10O0.box),((0,11836,12,0),P0L11836S12O0.box),((0,11840,0,0),P0L11840S0O0.box),((0,11840,1,0),P0L11840S1O0.box),((0,11841,1,0),P0L11841S1O0.box),((0,11845,0,0),P0L11845S0O0.box),((0,11845,1,0),P0L11845S1O0.box),((0,11846,0,0),P0L11846S0O0.box),((0,11846,1,0),P0L11846S1O0.box),((0,11846,2,0),P0L11846S2O0.box),((0,11846,3,0),P0L11846S3O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP0L11836S5O0 : source (0,11836,5,0) = some P0L11836S5O0.box := by decide +kernel
theorem sourceP0L11836S6O0 : source (0,11836,6,0) = some P0L11836S6O0.box := by decide +kernel
theorem sourceP0L11836S7O0 : source (0,11836,7,0) = some P0L11836S7O0.box := by decide +kernel
theorem sourceP0L11836S8O0 : source (0,11836,8,0) = some P0L11836S8O0.box := by decide +kernel
theorem sourceP0L11836S9O0 : source (0,11836,9,0) = some P0L11836S9O0.box := by decide +kernel
theorem sourceP0L11836S10O0 : source (0,11836,10,0) = some P0L11836S10O0.box := by decide +kernel
theorem sourceP0L11836S12O0 : source (0,11836,12,0) = some P0L11836S12O0.box := by decide +kernel
theorem sourceP0L11840S0O0 : source (0,11840,0,0) = some P0L11840S0O0.box := by decide +kernel
theorem sourceP0L11840S1O0 : source (0,11840,1,0) = some P0L11840S1O0.box := by decide +kernel
theorem sourceP0L11841S1O0 : source (0,11841,1,0) = some P0L11841S1O0.box := by decide +kernel
theorem sourceP0L11845S0O0 : source (0,11845,0,0) = some P0L11845S0O0.box := by decide +kernel
theorem sourceP0L11845S1O0 : source (0,11845,1,0) = some P0L11845S1O0.box := by decide +kernel
theorem sourceP0L11846S0O0 : source (0,11846,0,0) = some P0L11846S0O0.box := by decide +kernel
theorem sourceP0L11846S1O0 : source (0,11846,1,0) = some P0L11846S1O0.box := by decide +kernel
theorem sourceP0L11846S2O0 : source (0,11846,2,0) = some P0L11846S2O0.box := by decide +kernel
theorem sourceP0L11846S3O0 : source (0,11846,3,0) = some P0L11846S3O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (0,11836,5,0) ∨ k = (0,11836,6,0) ∨ k = (0,11836,7,0) ∨ k = (0,11836,8,0) ∨ k = (0,11836,9,0) ∨ k = (0,11836,10,0) ∨ k = (0,11836,12,0) ∨ k = (0,11840,0,0) ∨ k = (0,11840,1,0) ∨ k = (0,11841,1,0) ∨ k = (0,11845,0,0) ∨ k = (0,11845,1,0) ∨ k = (0,11846,0,0) ∨ k = (0,11846,1,0) ∨ k = (0,11846,2,0) ∨ k = (0,11846,3,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0000.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P0L11836S5O0.box = b := Option.some.inj (sourceP0L11836S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0044.rowP0L11836S5O0 p w inside
  · subst k
    have same : P0L11836S6O0.box = b := Option.some.inj (sourceP0L11836S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0044.rowP0L11836S6O0 p w inside
  · subst k
    have same : P0L11836S7O0.box = b := Option.some.inj (sourceP0L11836S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0044.rowP0L11836S7O0 p w inside
  · subst k
    have same : P0L11836S8O0.box = b := Option.some.inj (sourceP0L11836S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0044.rowP0L11836S8O0 p w inside
  · subst k
    have same : P0L11836S9O0.box = b := Option.some.inj (sourceP0L11836S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0044.rowP0L11836S9O0 p w inside
  · subst k
    have same : P0L11836S10O0.box = b := Option.some.inj (sourceP0L11836S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0044.rowP0L11836S10O0 p w inside
  · subst k
    have same : P0L11836S12O0.box = b := Option.some.inj (sourceP0L11836S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0044.rowP0L11836S12O0 p w inside
  · subst k
    have same : P0L11840S0O0.box = b := Option.some.inj (sourceP0L11840S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0044.rowP0L11840S0O0 p w inside
  · subst k
    have same : P0L11840S1O0.box = b := Option.some.inj (sourceP0L11840S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0044.rowP0L11840S1O0 p w inside
  · subst k
    have same : P0L11841S1O0.box = b := Option.some.inj (sourceP0L11841S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0044.rowP0L11841S1O0 p w inside
  · subst k
    have same : P0L11845S0O0.box = b := Option.some.inj (sourceP0L11845S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0044.rowP0L11845S0O0 p w inside
  · subst k
    have same : P0L11845S1O0.box = b := Option.some.inj (sourceP0L11845S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0044.rowP0L11845S1O0 p w inside
  · subst k
    have same : P0L11846S0O0.box = b := Option.some.inj (sourceP0L11846S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0044.rowP0L11846S0O0 p w inside
  · subst k
    have same : P0L11846S1O0.box = b := Option.some.inj (sourceP0L11846S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0044.rowP0L11846S1O0 p w inside
  · subst k
    have same : P0L11846S2O0.box = b := Option.some.inj (sourceP0L11846S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0044.rowP0L11846S2O0 p w inside
  · subst k
    have same : P0L11846S3O0.box = b := Option.some.inj (sourceP0L11846S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0044.rowP0L11846S3O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0000Block0044
