import Cloud.Route.Crop.AppliedLinksPart0369Block0005
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0369Block0005
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((369,793,0,0),P369L793S0O0.box),((369,796,0,0),P369L796S0O0.box),((369,796,1,0),P369L796S1O0.box),((369,812,1,0),P369L812S1O0.box),((369,812,3,0),P369L812S3O0.box),((369,827,0,0),P369L827S0O0.box),((369,928,4,0),P369L928S4O0.box),((369,928,8,0),P369L928S8O0.box),((369,941,9,0),P369L941S9O0.box),((369,949,4,0),P369L949S4O0.box),((369,949,6,0),P369L949S6O0.box),((369,949,8,0),P369L949S8O0.box),((369,1030,0,0),P369L1030S0O0.box),((369,1177,2,0),P369L1177S2O0.box),((369,1177,4,0),P369L1177S4O0.box),((369,1177,7,0),P369L1177S7O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP369L793S0O0 : source (369,793,0,0) = some P369L793S0O0.box := by decide +kernel
theorem sourceP369L796S0O0 : source (369,796,0,0) = some P369L796S0O0.box := by decide +kernel
theorem sourceP369L796S1O0 : source (369,796,1,0) = some P369L796S1O0.box := by decide +kernel
theorem sourceP369L812S1O0 : source (369,812,1,0) = some P369L812S1O0.box := by decide +kernel
theorem sourceP369L812S3O0 : source (369,812,3,0) = some P369L812S3O0.box := by decide +kernel
theorem sourceP369L827S0O0 : source (369,827,0,0) = some P369L827S0O0.box := by decide +kernel
theorem sourceP369L928S4O0 : source (369,928,4,0) = some P369L928S4O0.box := by decide +kernel
theorem sourceP369L928S8O0 : source (369,928,8,0) = some P369L928S8O0.box := by decide +kernel
theorem sourceP369L941S9O0 : source (369,941,9,0) = some P369L941S9O0.box := by decide +kernel
theorem sourceP369L949S4O0 : source (369,949,4,0) = some P369L949S4O0.box := by decide +kernel
theorem sourceP369L949S6O0 : source (369,949,6,0) = some P369L949S6O0.box := by decide +kernel
theorem sourceP369L949S8O0 : source (369,949,8,0) = some P369L949S8O0.box := by decide +kernel
theorem sourceP369L1030S0O0 : source (369,1030,0,0) = some P369L1030S0O0.box := by decide +kernel
theorem sourceP369L1177S2O0 : source (369,1177,2,0) = some P369L1177S2O0.box := by decide +kernel
theorem sourceP369L1177S4O0 : source (369,1177,4,0) = some P369L1177S4O0.box := by decide +kernel
theorem sourceP369L1177S7O0 : source (369,1177,7,0) = some P369L1177S7O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (369,793,0,0) ∨ k = (369,796,0,0) ∨ k = (369,796,1,0) ∨ k = (369,812,1,0) ∨ k = (369,812,3,0) ∨ k = (369,827,0,0) ∨ k = (369,928,4,0) ∨ k = (369,928,8,0) ∨ k = (369,941,9,0) ∨ k = (369,949,4,0) ∨ k = (369,949,6,0) ∨ k = (369,949,8,0) ∨ k = (369,1030,0,0) ∨ k = (369,1177,2,0) ∨ k = (369,1177,4,0) ∨ k = (369,1177,7,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0369.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P369L793S0O0.box = b := Option.some.inj (sourceP369L793S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0005.rowP369L793S0O0 p w inside
  · subst k
    have same : P369L796S0O0.box = b := Option.some.inj (sourceP369L796S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0005.rowP369L796S0O0 p w inside
  · subst k
    have same : P369L796S1O0.box = b := Option.some.inj (sourceP369L796S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0005.rowP369L796S1O0 p w inside
  · subst k
    have same : P369L812S1O0.box = b := Option.some.inj (sourceP369L812S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0005.rowP369L812S1O0 p w inside
  · subst k
    have same : P369L812S3O0.box = b := Option.some.inj (sourceP369L812S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0005.rowP369L812S3O0 p w inside
  · subst k
    have same : P369L827S0O0.box = b := Option.some.inj (sourceP369L827S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0005.rowP369L827S0O0 p w inside
  · subst k
    have same : P369L928S4O0.box = b := Option.some.inj (sourceP369L928S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0005.rowP369L928S4O0 p w inside
  · subst k
    have same : P369L928S8O0.box = b := Option.some.inj (sourceP369L928S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0005.rowP369L928S8O0 p w inside
  · subst k
    have same : P369L941S9O0.box = b := Option.some.inj (sourceP369L941S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0005.rowP369L941S9O0 p w inside
  · subst k
    have same : P369L949S4O0.box = b := Option.some.inj (sourceP369L949S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0005.rowP369L949S4O0 p w inside
  · subst k
    have same : P369L949S6O0.box = b := Option.some.inj (sourceP369L949S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0005.rowP369L949S6O0 p w inside
  · subst k
    have same : P369L949S8O0.box = b := Option.some.inj (sourceP369L949S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0005.rowP369L949S8O0 p w inside
  · subst k
    have same : P369L1030S0O0.box = b := Option.some.inj (sourceP369L1030S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0005.rowP369L1030S0O0 p w inside
  · subst k
    have same : P369L1177S2O0.box = b := Option.some.inj (sourceP369L1177S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0005.rowP369L1177S2O0 p w inside
  · subst k
    have same : P369L1177S4O0.box = b := Option.some.inj (sourceP369L1177S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0005.rowP369L1177S4O0 p w inside
  · subst k
    have same : P369L1177S7O0.box = b := Option.some.inj (sourceP369L1177S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0005.rowP369L1177S7O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0369Block0005
