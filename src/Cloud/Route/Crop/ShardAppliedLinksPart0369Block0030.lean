import Cloud.Route.Crop.AppliedLinksPart0369Block0030
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0369Block0030
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((369,4128,7,0),P369L4128S7O0.box),((369,4128,8,0),P369L4128S8O0.box),((369,4142,1,0),P369L4142S1O0.box),((369,4142,4,0),P369L4142S4O0.box),((369,4142,5,0),P369L4142S5O0.box),((369,4142,6,0),P369L4142S6O0.box),((369,4142,7,0),P369L4142S7O0.box),((369,4203,1,0),P369L4203S1O0.box),((369,4426,0,0),P369L4426S0O0.box),((369,4614,0,0),P369L4614S0O0.box),((369,4925,2,0),P369L4925S2O0.box),((369,4925,4,0),P369L4925S4O0.box),((369,4926,0,0),P369L4926S0O0.box),((369,4929,4,0),P369L4929S4O0.box),((369,4998,0,0),P369L4998S0O0.box),((369,5015,0,0),P369L5015S0O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP369L4128S7O0 : source (369,4128,7,0) = some P369L4128S7O0.box := by decide +kernel
theorem sourceP369L4128S8O0 : source (369,4128,8,0) = some P369L4128S8O0.box := by decide +kernel
theorem sourceP369L4142S1O0 : source (369,4142,1,0) = some P369L4142S1O0.box := by decide +kernel
theorem sourceP369L4142S4O0 : source (369,4142,4,0) = some P369L4142S4O0.box := by decide +kernel
theorem sourceP369L4142S5O0 : source (369,4142,5,0) = some P369L4142S5O0.box := by decide +kernel
theorem sourceP369L4142S6O0 : source (369,4142,6,0) = some P369L4142S6O0.box := by decide +kernel
theorem sourceP369L4142S7O0 : source (369,4142,7,0) = some P369L4142S7O0.box := by decide +kernel
theorem sourceP369L4203S1O0 : source (369,4203,1,0) = some P369L4203S1O0.box := by decide +kernel
theorem sourceP369L4426S0O0 : source (369,4426,0,0) = some P369L4426S0O0.box := by decide +kernel
theorem sourceP369L4614S0O0 : source (369,4614,0,0) = some P369L4614S0O0.box := by decide +kernel
theorem sourceP369L4925S2O0 : source (369,4925,2,0) = some P369L4925S2O0.box := by decide +kernel
theorem sourceP369L4925S4O0 : source (369,4925,4,0) = some P369L4925S4O0.box := by decide +kernel
theorem sourceP369L4926S0O0 : source (369,4926,0,0) = some P369L4926S0O0.box := by decide +kernel
theorem sourceP369L4929S4O0 : source (369,4929,4,0) = some P369L4929S4O0.box := by decide +kernel
theorem sourceP369L4998S0O0 : source (369,4998,0,0) = some P369L4998S0O0.box := by decide +kernel
theorem sourceP369L5015S0O0 : source (369,5015,0,0) = some P369L5015S0O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (369,4128,7,0) ∨ k = (369,4128,8,0) ∨ k = (369,4142,1,0) ∨ k = (369,4142,4,0) ∨ k = (369,4142,5,0) ∨ k = (369,4142,6,0) ∨ k = (369,4142,7,0) ∨ k = (369,4203,1,0) ∨ k = (369,4426,0,0) ∨ k = (369,4614,0,0) ∨ k = (369,4925,2,0) ∨ k = (369,4925,4,0) ∨ k = (369,4926,0,0) ∨ k = (369,4929,4,0) ∨ k = (369,4998,0,0) ∨ k = (369,5015,0,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0369.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P369L4128S7O0.box = b := Option.some.inj (sourceP369L4128S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0030.rowP369L4128S7O0 p w inside
  · subst k
    have same : P369L4128S8O0.box = b := Option.some.inj (sourceP369L4128S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0030.rowP369L4128S8O0 p w inside
  · subst k
    have same : P369L4142S1O0.box = b := Option.some.inj (sourceP369L4142S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0030.rowP369L4142S1O0 p w inside
  · subst k
    have same : P369L4142S4O0.box = b := Option.some.inj (sourceP369L4142S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0030.rowP369L4142S4O0 p w inside
  · subst k
    have same : P369L4142S5O0.box = b := Option.some.inj (sourceP369L4142S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0030.rowP369L4142S5O0 p w inside
  · subst k
    have same : P369L4142S6O0.box = b := Option.some.inj (sourceP369L4142S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0030.rowP369L4142S6O0 p w inside
  · subst k
    have same : P369L4142S7O0.box = b := Option.some.inj (sourceP369L4142S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0030.rowP369L4142S7O0 p w inside
  · subst k
    have same : P369L4203S1O0.box = b := Option.some.inj (sourceP369L4203S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0030.rowP369L4203S1O0 p w inside
  · subst k
    have same : P369L4426S0O0.box = b := Option.some.inj (sourceP369L4426S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0030.rowP369L4426S0O0 p w inside
  · subst k
    have same : P369L4614S0O0.box = b := Option.some.inj (sourceP369L4614S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0030.rowP369L4614S0O0 p w inside
  · subst k
    have same : P369L4925S2O0.box = b := Option.some.inj (sourceP369L4925S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0030.rowP369L4925S2O0 p w inside
  · subst k
    have same : P369L4925S4O0.box = b := Option.some.inj (sourceP369L4925S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0030.rowP369L4925S4O0 p w inside
  · subst k
    have same : P369L4926S0O0.box = b := Option.some.inj (sourceP369L4926S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0030.rowP369L4926S0O0 p w inside
  · subst k
    have same : P369L4929S4O0.box = b := Option.some.inj (sourceP369L4929S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0030.rowP369L4929S4O0 p w inside
  · subst k
    have same : P369L4998S0O0.box = b := Option.some.inj (sourceP369L4998S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0030.rowP369L4998S0O0 p w inside
  · subst k
    have same : P369L5015S0O0.box = b := Option.some.inj (sourceP369L5015S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0030.rowP369L5015S0O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0369Block0030
