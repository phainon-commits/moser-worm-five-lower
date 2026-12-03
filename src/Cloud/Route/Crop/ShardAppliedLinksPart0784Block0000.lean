import Cloud.Route.Crop.AppliedLinksPart0784Block0000
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0784Block0000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((784,348,0,0),P784L348S0O0.box),((784,348,2,0),P784L348S2O0.box),((784,398,0,0),P784L398S0O0.box),((784,398,1,0),P784L398S1O0.box),((784,398,6,0),P784L398S6O0.box),((784,413,0,0),P784L413S0O0.box),((784,413,1,0),P784L413S1O0.box),((784,413,2,0),P784L413S2O0.box),((784,413,4,0),P784L413S4O0.box),((784,413,6,0),P784L413S6O0.box),((784,413,8,0),P784L413S8O0.box),((784,413,10,0),P784L413S10O0.box),((784,413,11,0),P784L413S11O0.box),((784,413,12,0),P784L413S12O0.box),((784,413,13,0),P784L413S13O0.box),((784,413,14,0),P784L413S14O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP784L348S0O0 : source (784,348,0,0) = some P784L348S0O0.box := by decide +kernel
theorem sourceP784L348S2O0 : source (784,348,2,0) = some P784L348S2O0.box := by decide +kernel
theorem sourceP784L398S0O0 : source (784,398,0,0) = some P784L398S0O0.box := by decide +kernel
theorem sourceP784L398S1O0 : source (784,398,1,0) = some P784L398S1O0.box := by decide +kernel
theorem sourceP784L398S6O0 : source (784,398,6,0) = some P784L398S6O0.box := by decide +kernel
theorem sourceP784L413S0O0 : source (784,413,0,0) = some P784L413S0O0.box := by decide +kernel
theorem sourceP784L413S1O0 : source (784,413,1,0) = some P784L413S1O0.box := by decide +kernel
theorem sourceP784L413S2O0 : source (784,413,2,0) = some P784L413S2O0.box := by decide +kernel
theorem sourceP784L413S4O0 : source (784,413,4,0) = some P784L413S4O0.box := by decide +kernel
theorem sourceP784L413S6O0 : source (784,413,6,0) = some P784L413S6O0.box := by decide +kernel
theorem sourceP784L413S8O0 : source (784,413,8,0) = some P784L413S8O0.box := by decide +kernel
theorem sourceP784L413S10O0 : source (784,413,10,0) = some P784L413S10O0.box := by decide +kernel
theorem sourceP784L413S11O0 : source (784,413,11,0) = some P784L413S11O0.box := by decide +kernel
theorem sourceP784L413S12O0 : source (784,413,12,0) = some P784L413S12O0.box := by decide +kernel
theorem sourceP784L413S13O0 : source (784,413,13,0) = some P784L413S13O0.box := by decide +kernel
theorem sourceP784L413S14O0 : source (784,413,14,0) = some P784L413S14O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (784,348,0,0) ∨ k = (784,348,2,0) ∨ k = (784,398,0,0) ∨ k = (784,398,1,0) ∨ k = (784,398,6,0) ∨ k = (784,413,0,0) ∨ k = (784,413,1,0) ∨ k = (784,413,2,0) ∨ k = (784,413,4,0) ∨ k = (784,413,6,0) ∨ k = (784,413,8,0) ∨ k = (784,413,10,0) ∨ k = (784,413,11,0) ∨ k = (784,413,12,0) ∨ k = (784,413,13,0) ∨ k = (784,413,14,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0784.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P784L348S0O0.box = b := Option.some.inj (sourceP784L348S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0000.rowP784L348S0O0 p w inside
  · subst k
    have same : P784L348S2O0.box = b := Option.some.inj (sourceP784L348S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0000.rowP784L348S2O0 p w inside
  · subst k
    have same : P784L398S0O0.box = b := Option.some.inj (sourceP784L398S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0000.rowP784L398S0O0 p w inside
  · subst k
    have same : P784L398S1O0.box = b := Option.some.inj (sourceP784L398S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0000.rowP784L398S1O0 p w inside
  · subst k
    have same : P784L398S6O0.box = b := Option.some.inj (sourceP784L398S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0000.rowP784L398S6O0 p w inside
  · subst k
    have same : P784L413S0O0.box = b := Option.some.inj (sourceP784L413S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0000.rowP784L413S0O0 p w inside
  · subst k
    have same : P784L413S1O0.box = b := Option.some.inj (sourceP784L413S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0000.rowP784L413S1O0 p w inside
  · subst k
    have same : P784L413S2O0.box = b := Option.some.inj (sourceP784L413S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0000.rowP784L413S2O0 p w inside
  · subst k
    have same : P784L413S4O0.box = b := Option.some.inj (sourceP784L413S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0000.rowP784L413S4O0 p w inside
  · subst k
    have same : P784L413S6O0.box = b := Option.some.inj (sourceP784L413S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0000.rowP784L413S6O0 p w inside
  · subst k
    have same : P784L413S8O0.box = b := Option.some.inj (sourceP784L413S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0000.rowP784L413S8O0 p w inside
  · subst k
    have same : P784L413S10O0.box = b := Option.some.inj (sourceP784L413S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0000.rowP784L413S10O0 p w inside
  · subst k
    have same : P784L413S11O0.box = b := Option.some.inj (sourceP784L413S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0000.rowP784L413S11O0 p w inside
  · subst k
    have same : P784L413S12O0.box = b := Option.some.inj (sourceP784L413S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0000.rowP784L413S12O0 p w inside
  · subst k
    have same : P784L413S13O0.box = b := Option.some.inj (sourceP784L413S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0000.rowP784L413S13O0 p w inside
  · subst k
    have same : P784L413S14O0.box = b := Option.some.inj (sourceP784L413S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0784Block0000.rowP784L413S14O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0784Block0000
