import Cloud.Route.Crop.AppliedLinksPart0880Block0015
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0880Block0015
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((880,11791,23,0),P880L11791S23O0.box),((880,11791,24,0),P880L11791S24O0.box),((880,11791,25,0),P880L11791S25O0.box),((880,11791,36,0),P880L11791S36O0.box),((880,11794,0,0),P880L11794S0O0.box),((880,11802,17,0),P880L11802S17O0.box),((880,11803,2,0),P880L11803S2O0.box),((880,11803,6,0),P880L11803S6O0.box),((880,11809,0,0),P880L11809S0O0.box),((880,11809,1,0),P880L11809S1O0.box),((880,11815,2,0),P880L11815S2O0.box),((880,11829,0,0),P880L11829S0O0.box),((880,11829,1,0),P880L11829S1O0.box),((880,11831,0,0),P880L11831S0O0.box),((880,11831,1,0),P880L11831S1O0.box),((880,11831,2,0),P880L11831S2O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP880L11791S23O0 : source (880,11791,23,0) = some P880L11791S23O0.box := by decide +kernel
theorem sourceP880L11791S24O0 : source (880,11791,24,0) = some P880L11791S24O0.box := by decide +kernel
theorem sourceP880L11791S25O0 : source (880,11791,25,0) = some P880L11791S25O0.box := by decide +kernel
theorem sourceP880L11791S36O0 : source (880,11791,36,0) = some P880L11791S36O0.box := by decide +kernel
theorem sourceP880L11794S0O0 : source (880,11794,0,0) = some P880L11794S0O0.box := by decide +kernel
theorem sourceP880L11802S17O0 : source (880,11802,17,0) = some P880L11802S17O0.box := by decide +kernel
theorem sourceP880L11803S2O0 : source (880,11803,2,0) = some P880L11803S2O0.box := by decide +kernel
theorem sourceP880L11803S6O0 : source (880,11803,6,0) = some P880L11803S6O0.box := by decide +kernel
theorem sourceP880L11809S0O0 : source (880,11809,0,0) = some P880L11809S0O0.box := by decide +kernel
theorem sourceP880L11809S1O0 : source (880,11809,1,0) = some P880L11809S1O0.box := by decide +kernel
theorem sourceP880L11815S2O0 : source (880,11815,2,0) = some P880L11815S2O0.box := by decide +kernel
theorem sourceP880L11829S0O0 : source (880,11829,0,0) = some P880L11829S0O0.box := by decide +kernel
theorem sourceP880L11829S1O0 : source (880,11829,1,0) = some P880L11829S1O0.box := by decide +kernel
theorem sourceP880L11831S0O0 : source (880,11831,0,0) = some P880L11831S0O0.box := by decide +kernel
theorem sourceP880L11831S1O0 : source (880,11831,1,0) = some P880L11831S1O0.box := by decide +kernel
theorem sourceP880L11831S2O0 : source (880,11831,2,0) = some P880L11831S2O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (880,11791,23,0) ∨ k = (880,11791,24,0) ∨ k = (880,11791,25,0) ∨ k = (880,11791,36,0) ∨ k = (880,11794,0,0) ∨ k = (880,11802,17,0) ∨ k = (880,11803,2,0) ∨ k = (880,11803,6,0) ∨ k = (880,11809,0,0) ∨ k = (880,11809,1,0) ∨ k = (880,11815,2,0) ∨ k = (880,11829,0,0) ∨ k = (880,11829,1,0) ∨ k = (880,11831,0,0) ∨ k = (880,11831,1,0) ∨ k = (880,11831,2,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0880.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P880L11791S23O0.box = b := Option.some.inj (sourceP880L11791S23O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0015.rowP880L11791S23O0 p w inside
  · subst k
    have same : P880L11791S24O0.box = b := Option.some.inj (sourceP880L11791S24O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0015.rowP880L11791S24O0 p w inside
  · subst k
    have same : P880L11791S25O0.box = b := Option.some.inj (sourceP880L11791S25O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0015.rowP880L11791S25O0 p w inside
  · subst k
    have same : P880L11791S36O0.box = b := Option.some.inj (sourceP880L11791S36O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0015.rowP880L11791S36O0 p w inside
  · subst k
    have same : P880L11794S0O0.box = b := Option.some.inj (sourceP880L11794S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0015.rowP880L11794S0O0 p w inside
  · subst k
    have same : P880L11802S17O0.box = b := Option.some.inj (sourceP880L11802S17O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0015.rowP880L11802S17O0 p w inside
  · subst k
    have same : P880L11803S2O0.box = b := Option.some.inj (sourceP880L11803S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0015.rowP880L11803S2O0 p w inside
  · subst k
    have same : P880L11803S6O0.box = b := Option.some.inj (sourceP880L11803S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0015.rowP880L11803S6O0 p w inside
  · subst k
    have same : P880L11809S0O0.box = b := Option.some.inj (sourceP880L11809S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0015.rowP880L11809S0O0 p w inside
  · subst k
    have same : P880L11809S1O0.box = b := Option.some.inj (sourceP880L11809S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0015.rowP880L11809S1O0 p w inside
  · subst k
    have same : P880L11815S2O0.box = b := Option.some.inj (sourceP880L11815S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0015.rowP880L11815S2O0 p w inside
  · subst k
    have same : P880L11829S0O0.box = b := Option.some.inj (sourceP880L11829S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0015.rowP880L11829S0O0 p w inside
  · subst k
    have same : P880L11829S1O0.box = b := Option.some.inj (sourceP880L11829S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0015.rowP880L11829S1O0 p w inside
  · subst k
    have same : P880L11831S0O0.box = b := Option.some.inj (sourceP880L11831S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0015.rowP880L11831S0O0 p w inside
  · subst k
    have same : P880L11831S1O0.box = b := Option.some.inj (sourceP880L11831S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0015.rowP880L11831S1O0 p w inside
  · subst k
    have same : P880L11831S2O0.box = b := Option.some.inj (sourceP880L11831S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0015.rowP880L11831S2O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0880Block0015
