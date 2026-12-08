import Cloud.Route.Crop.AppliedLinksPart0737Block0004
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0737Block0004
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((737,1031,14,0),P737L1031S14O0.box),((737,1031,15,0),P737L1031S15O0.box),((737,1031,16,0),P737L1031S16O0.box),((737,1031,17,0),P737L1031S17O0.box),((737,1031,18,0),P737L1031S18O0.box),((737,1031,19,0),P737L1031S19O0.box),((737,1031,20,0),P737L1031S20O0.box),((737,1031,21,0),P737L1031S21O0.box),((737,1031,22,0),P737L1031S22O0.box),((737,1031,23,0),P737L1031S23O0.box),((737,1031,24,0),P737L1031S24O0.box),((737,1031,25,0),P737L1031S25O0.box),((737,1032,0,0),P737L1032S0O0.box),((737,1032,1,0),P737L1032S1O0.box),((737,1032,2,0),P737L1032S2O0.box),((737,1032,3,0),P737L1032S3O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP737L1031S14O0 : source (737,1031,14,0) = some P737L1031S14O0.box := by decide +kernel
theorem sourceP737L1031S15O0 : source (737,1031,15,0) = some P737L1031S15O0.box := by decide +kernel
theorem sourceP737L1031S16O0 : source (737,1031,16,0) = some P737L1031S16O0.box := by decide +kernel
theorem sourceP737L1031S17O0 : source (737,1031,17,0) = some P737L1031S17O0.box := by decide +kernel
theorem sourceP737L1031S18O0 : source (737,1031,18,0) = some P737L1031S18O0.box := by decide +kernel
theorem sourceP737L1031S19O0 : source (737,1031,19,0) = some P737L1031S19O0.box := by decide +kernel
theorem sourceP737L1031S20O0 : source (737,1031,20,0) = some P737L1031S20O0.box := by decide +kernel
theorem sourceP737L1031S21O0 : source (737,1031,21,0) = some P737L1031S21O0.box := by decide +kernel
theorem sourceP737L1031S22O0 : source (737,1031,22,0) = some P737L1031S22O0.box := by decide +kernel
theorem sourceP737L1031S23O0 : source (737,1031,23,0) = some P737L1031S23O0.box := by decide +kernel
theorem sourceP737L1031S24O0 : source (737,1031,24,0) = some P737L1031S24O0.box := by decide +kernel
theorem sourceP737L1031S25O0 : source (737,1031,25,0) = some P737L1031S25O0.box := by decide +kernel
theorem sourceP737L1032S0O0 : source (737,1032,0,0) = some P737L1032S0O0.box := by decide +kernel
theorem sourceP737L1032S1O0 : source (737,1032,1,0) = some P737L1032S1O0.box := by decide +kernel
theorem sourceP737L1032S2O0 : source (737,1032,2,0) = some P737L1032S2O0.box := by decide +kernel
theorem sourceP737L1032S3O0 : source (737,1032,3,0) = some P737L1032S3O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (737,1031,14,0) ∨ k = (737,1031,15,0) ∨ k = (737,1031,16,0) ∨ k = (737,1031,17,0) ∨ k = (737,1031,18,0) ∨ k = (737,1031,19,0) ∨ k = (737,1031,20,0) ∨ k = (737,1031,21,0) ∨ k = (737,1031,22,0) ∨ k = (737,1031,23,0) ∨ k = (737,1031,24,0) ∨ k = (737,1031,25,0) ∨ k = (737,1032,0,0) ∨ k = (737,1032,1,0) ∨ k = (737,1032,2,0) ∨ k = (737,1032,3,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0737.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P737L1031S14O0.box = b := Option.some.inj (sourceP737L1031S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0737Block0004.rowP737L1031S14O0 p w inside
  · subst k
    have same : P737L1031S15O0.box = b := Option.some.inj (sourceP737L1031S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0737Block0004.rowP737L1031S15O0 p w inside
  · subst k
    have same : P737L1031S16O0.box = b := Option.some.inj (sourceP737L1031S16O0.symm.trans found)
    subst b
    exact AppliedLinksPart0737Block0004.rowP737L1031S16O0 p w inside
  · subst k
    have same : P737L1031S17O0.box = b := Option.some.inj (sourceP737L1031S17O0.symm.trans found)
    subst b
    exact AppliedLinksPart0737Block0004.rowP737L1031S17O0 p w inside
  · subst k
    have same : P737L1031S18O0.box = b := Option.some.inj (sourceP737L1031S18O0.symm.trans found)
    subst b
    exact AppliedLinksPart0737Block0004.rowP737L1031S18O0 p w inside
  · subst k
    have same : P737L1031S19O0.box = b := Option.some.inj (sourceP737L1031S19O0.symm.trans found)
    subst b
    exact AppliedLinksPart0737Block0004.rowP737L1031S19O0 p w inside
  · subst k
    have same : P737L1031S20O0.box = b := Option.some.inj (sourceP737L1031S20O0.symm.trans found)
    subst b
    exact AppliedLinksPart0737Block0004.rowP737L1031S20O0 p w inside
  · subst k
    have same : P737L1031S21O0.box = b := Option.some.inj (sourceP737L1031S21O0.symm.trans found)
    subst b
    exact AppliedLinksPart0737Block0004.rowP737L1031S21O0 p w inside
  · subst k
    have same : P737L1031S22O0.box = b := Option.some.inj (sourceP737L1031S22O0.symm.trans found)
    subst b
    exact AppliedLinksPart0737Block0004.rowP737L1031S22O0 p w inside
  · subst k
    have same : P737L1031S23O0.box = b := Option.some.inj (sourceP737L1031S23O0.symm.trans found)
    subst b
    exact AppliedLinksPart0737Block0004.rowP737L1031S23O0 p w inside
  · subst k
    have same : P737L1031S24O0.box = b := Option.some.inj (sourceP737L1031S24O0.symm.trans found)
    subst b
    exact AppliedLinksPart0737Block0004.rowP737L1031S24O0 p w inside
  · subst k
    have same : P737L1031S25O0.box = b := Option.some.inj (sourceP737L1031S25O0.symm.trans found)
    subst b
    exact AppliedLinksPart0737Block0004.rowP737L1031S25O0 p w inside
  · subst k
    have same : P737L1032S0O0.box = b := Option.some.inj (sourceP737L1032S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0737Block0004.rowP737L1032S0O0 p w inside
  · subst k
    have same : P737L1032S1O0.box = b := Option.some.inj (sourceP737L1032S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0737Block0004.rowP737L1032S1O0 p w inside
  · subst k
    have same : P737L1032S2O0.box = b := Option.some.inj (sourceP737L1032S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0737Block0004.rowP737L1032S2O0 p w inside
  · subst k
    have same : P737L1032S3O0.box = b := Option.some.inj (sourceP737L1032S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0737Block0004.rowP737L1032S3O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0737Block0004
