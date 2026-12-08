import Cloud.Route.Crop.AppliedLinksPart0783Block0016
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0783Block0016
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((783,1816,12,0),P783L1816S12O0.box),((783,1816,13,0),P783L1816S13O0.box),((783,1816,14,0),P783L1816S14O0.box),((783,1816,16,0),P783L1816S16O0.box),((783,1816,18,0),P783L1816S18O0.box),((783,1819,0,0),P783L1819S0O0.box),((783,1825,5,0),P783L1825S5O0.box),((783,1831,0,0),P783L1831S0O0.box),((783,1831,1,0),P783L1831S1O0.box),((783,1831,2,0),P783L1831S2O0.box),((783,1831,5,0),P783L1831S5O0.box),((783,1831,6,0),P783L1831S6O0.box),((783,1831,9,0),P783L1831S9O0.box),((783,1831,10,0),P783L1831S10O0.box),((783,1831,11,0),P783L1831S11O0.box),((783,1831,12,0),P783L1831S12O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP783L1816S12O0 : source (783,1816,12,0) = some P783L1816S12O0.box := by decide +kernel
theorem sourceP783L1816S13O0 : source (783,1816,13,0) = some P783L1816S13O0.box := by decide +kernel
theorem sourceP783L1816S14O0 : source (783,1816,14,0) = some P783L1816S14O0.box := by decide +kernel
theorem sourceP783L1816S16O0 : source (783,1816,16,0) = some P783L1816S16O0.box := by decide +kernel
theorem sourceP783L1816S18O0 : source (783,1816,18,0) = some P783L1816S18O0.box := by decide +kernel
theorem sourceP783L1819S0O0 : source (783,1819,0,0) = some P783L1819S0O0.box := by decide +kernel
theorem sourceP783L1825S5O0 : source (783,1825,5,0) = some P783L1825S5O0.box := by decide +kernel
theorem sourceP783L1831S0O0 : source (783,1831,0,0) = some P783L1831S0O0.box := by decide +kernel
theorem sourceP783L1831S1O0 : source (783,1831,1,0) = some P783L1831S1O0.box := by decide +kernel
theorem sourceP783L1831S2O0 : source (783,1831,2,0) = some P783L1831S2O0.box := by decide +kernel
theorem sourceP783L1831S5O0 : source (783,1831,5,0) = some P783L1831S5O0.box := by decide +kernel
theorem sourceP783L1831S6O0 : source (783,1831,6,0) = some P783L1831S6O0.box := by decide +kernel
theorem sourceP783L1831S9O0 : source (783,1831,9,0) = some P783L1831S9O0.box := by decide +kernel
theorem sourceP783L1831S10O0 : source (783,1831,10,0) = some P783L1831S10O0.box := by decide +kernel
theorem sourceP783L1831S11O0 : source (783,1831,11,0) = some P783L1831S11O0.box := by decide +kernel
theorem sourceP783L1831S12O0 : source (783,1831,12,0) = some P783L1831S12O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (783,1816,12,0) ∨ k = (783,1816,13,0) ∨ k = (783,1816,14,0) ∨ k = (783,1816,16,0) ∨ k = (783,1816,18,0) ∨ k = (783,1819,0,0) ∨ k = (783,1825,5,0) ∨ k = (783,1831,0,0) ∨ k = (783,1831,1,0) ∨ k = (783,1831,2,0) ∨ k = (783,1831,5,0) ∨ k = (783,1831,6,0) ∨ k = (783,1831,9,0) ∨ k = (783,1831,10,0) ∨ k = (783,1831,11,0) ∨ k = (783,1831,12,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0783.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P783L1816S12O0.box = b := Option.some.inj (sourceP783L1816S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0016.rowP783L1816S12O0 p w inside
  · subst k
    have same : P783L1816S13O0.box = b := Option.some.inj (sourceP783L1816S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0016.rowP783L1816S13O0 p w inside
  · subst k
    have same : P783L1816S14O0.box = b := Option.some.inj (sourceP783L1816S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0016.rowP783L1816S14O0 p w inside
  · subst k
    have same : P783L1816S16O0.box = b := Option.some.inj (sourceP783L1816S16O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0016.rowP783L1816S16O0 p w inside
  · subst k
    have same : P783L1816S18O0.box = b := Option.some.inj (sourceP783L1816S18O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0016.rowP783L1816S18O0 p w inside
  · subst k
    have same : P783L1819S0O0.box = b := Option.some.inj (sourceP783L1819S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0016.rowP783L1819S0O0 p w inside
  · subst k
    have same : P783L1825S5O0.box = b := Option.some.inj (sourceP783L1825S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0016.rowP783L1825S5O0 p w inside
  · subst k
    have same : P783L1831S0O0.box = b := Option.some.inj (sourceP783L1831S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0016.rowP783L1831S0O0 p w inside
  · subst k
    have same : P783L1831S1O0.box = b := Option.some.inj (sourceP783L1831S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0016.rowP783L1831S1O0 p w inside
  · subst k
    have same : P783L1831S2O0.box = b := Option.some.inj (sourceP783L1831S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0016.rowP783L1831S2O0 p w inside
  · subst k
    have same : P783L1831S5O0.box = b := Option.some.inj (sourceP783L1831S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0016.rowP783L1831S5O0 p w inside
  · subst k
    have same : P783L1831S6O0.box = b := Option.some.inj (sourceP783L1831S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0016.rowP783L1831S6O0 p w inside
  · subst k
    have same : P783L1831S9O0.box = b := Option.some.inj (sourceP783L1831S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0016.rowP783L1831S9O0 p w inside
  · subst k
    have same : P783L1831S10O0.box = b := Option.some.inj (sourceP783L1831S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0016.rowP783L1831S10O0 p w inside
  · subst k
    have same : P783L1831S11O0.box = b := Option.some.inj (sourceP783L1831S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0016.rowP783L1831S11O0 p w inside
  · subst k
    have same : P783L1831S12O0.box = b := Option.some.inj (sourceP783L1831S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0016.rowP783L1831S12O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0783Block0016
