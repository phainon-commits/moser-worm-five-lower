import Cloud.Route.Crop.AppliedLinksPart0015Block0007
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0015Block0007
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((15,3954,9,0),P15L3954S9O0.box),((15,3954,10,0),P15L3954S10O0.box),((15,3954,13,0),P15L3954S13O0.box),((15,3962,0,0),P15L3962S0O0.box),((15,3962,1,0),P15L3962S1O0.box),((15,4004,1,0),P15L4004S1O0.box),((15,4004,2,0),P15L4004S2O0.box),((15,4004,4,0),P15L4004S4O0.box),((15,4045,0,0),P15L4045S0O0.box),((15,4045,1,0),P15L4045S1O0.box),((15,4162,0,0),P15L4162S0O0.box),((15,4162,1,0),P15L4162S1O0.box),((15,4162,2,0),P15L4162S2O0.box),((15,4162,4,0),P15L4162S4O0.box),((15,4162,6,0),P15L4162S6O0.box),((15,4162,7,0),P15L4162S7O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP15L3954S9O0 : source (15,3954,9,0) = some P15L3954S9O0.box := by decide +kernel
theorem sourceP15L3954S10O0 : source (15,3954,10,0) = some P15L3954S10O0.box := by decide +kernel
theorem sourceP15L3954S13O0 : source (15,3954,13,0) = some P15L3954S13O0.box := by decide +kernel
theorem sourceP15L3962S0O0 : source (15,3962,0,0) = some P15L3962S0O0.box := by decide +kernel
theorem sourceP15L3962S1O0 : source (15,3962,1,0) = some P15L3962S1O0.box := by decide +kernel
theorem sourceP15L4004S1O0 : source (15,4004,1,0) = some P15L4004S1O0.box := by decide +kernel
theorem sourceP15L4004S2O0 : source (15,4004,2,0) = some P15L4004S2O0.box := by decide +kernel
theorem sourceP15L4004S4O0 : source (15,4004,4,0) = some P15L4004S4O0.box := by decide +kernel
theorem sourceP15L4045S0O0 : source (15,4045,0,0) = some P15L4045S0O0.box := by decide +kernel
theorem sourceP15L4045S1O0 : source (15,4045,1,0) = some P15L4045S1O0.box := by decide +kernel
theorem sourceP15L4162S0O0 : source (15,4162,0,0) = some P15L4162S0O0.box := by decide +kernel
theorem sourceP15L4162S1O0 : source (15,4162,1,0) = some P15L4162S1O0.box := by decide +kernel
theorem sourceP15L4162S2O0 : source (15,4162,2,0) = some P15L4162S2O0.box := by decide +kernel
theorem sourceP15L4162S4O0 : source (15,4162,4,0) = some P15L4162S4O0.box := by decide +kernel
theorem sourceP15L4162S6O0 : source (15,4162,6,0) = some P15L4162S6O0.box := by decide +kernel
theorem sourceP15L4162S7O0 : source (15,4162,7,0) = some P15L4162S7O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (15,3954,9,0) ∨ k = (15,3954,10,0) ∨ k = (15,3954,13,0) ∨ k = (15,3962,0,0) ∨ k = (15,3962,1,0) ∨ k = (15,4004,1,0) ∨ k = (15,4004,2,0) ∨ k = (15,4004,4,0) ∨ k = (15,4045,0,0) ∨ k = (15,4045,1,0) ∨ k = (15,4162,0,0) ∨ k = (15,4162,1,0) ∨ k = (15,4162,2,0) ∨ k = (15,4162,4,0) ∨ k = (15,4162,6,0) ∨ k = (15,4162,7,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0015.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P15L3954S9O0.box = b := Option.some.inj (sourceP15L3954S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0007.rowP15L3954S9O0 p w inside
  · subst k
    have same : P15L3954S10O0.box = b := Option.some.inj (sourceP15L3954S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0007.rowP15L3954S10O0 p w inside
  · subst k
    have same : P15L3954S13O0.box = b := Option.some.inj (sourceP15L3954S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0007.rowP15L3954S13O0 p w inside
  · subst k
    have same : P15L3962S0O0.box = b := Option.some.inj (sourceP15L3962S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0007.rowP15L3962S0O0 p w inside
  · subst k
    have same : P15L3962S1O0.box = b := Option.some.inj (sourceP15L3962S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0007.rowP15L3962S1O0 p w inside
  · subst k
    have same : P15L4004S1O0.box = b := Option.some.inj (sourceP15L4004S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0007.rowP15L4004S1O0 p w inside
  · subst k
    have same : P15L4004S2O0.box = b := Option.some.inj (sourceP15L4004S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0007.rowP15L4004S2O0 p w inside
  · subst k
    have same : P15L4004S4O0.box = b := Option.some.inj (sourceP15L4004S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0007.rowP15L4004S4O0 p w inside
  · subst k
    have same : P15L4045S0O0.box = b := Option.some.inj (sourceP15L4045S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0007.rowP15L4045S0O0 p w inside
  · subst k
    have same : P15L4045S1O0.box = b := Option.some.inj (sourceP15L4045S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0007.rowP15L4045S1O0 p w inside
  · subst k
    have same : P15L4162S0O0.box = b := Option.some.inj (sourceP15L4162S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0007.rowP15L4162S0O0 p w inside
  · subst k
    have same : P15L4162S1O0.box = b := Option.some.inj (sourceP15L4162S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0007.rowP15L4162S1O0 p w inside
  · subst k
    have same : P15L4162S2O0.box = b := Option.some.inj (sourceP15L4162S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0007.rowP15L4162S2O0 p w inside
  · subst k
    have same : P15L4162S4O0.box = b := Option.some.inj (sourceP15L4162S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0007.rowP15L4162S4O0 p w inside
  · subst k
    have same : P15L4162S6O0.box = b := Option.some.inj (sourceP15L4162S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0007.rowP15L4162S6O0 p w inside
  · subst k
    have same : P15L4162S7O0.box = b := Option.some.inj (sourceP15L4162S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0015Block0007.rowP15L4162S7O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0015Block0007
