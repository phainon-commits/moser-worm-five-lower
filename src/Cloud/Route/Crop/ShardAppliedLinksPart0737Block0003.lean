import Cloud.Route.Crop.AppliedLinksPart0737Block0003
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0737Block0003
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((737,1027,7,0),P737L1027S7O0.box),((737,1027,8,0),P737L1027S8O0.box),((737,1031,0,0),P737L1031S0O0.box),((737,1031,1,0),P737L1031S1O0.box),((737,1031,2,0),P737L1031S2O0.box),((737,1031,3,0),P737L1031S3O0.box),((737,1031,4,0),P737L1031S4O0.box),((737,1031,5,0),P737L1031S5O0.box),((737,1031,6,0),P737L1031S6O0.box),((737,1031,7,0),P737L1031S7O0.box),((737,1031,8,0),P737L1031S8O0.box),((737,1031,9,0),P737L1031S9O0.box),((737,1031,10,0),P737L1031S10O0.box),((737,1031,11,0),P737L1031S11O0.box),((737,1031,12,0),P737L1031S12O0.box),((737,1031,13,0),P737L1031S13O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP737L1027S7O0 : source (737,1027,7,0) = some P737L1027S7O0.box := by decide +kernel
theorem sourceP737L1027S8O0 : source (737,1027,8,0) = some P737L1027S8O0.box := by decide +kernel
theorem sourceP737L1031S0O0 : source (737,1031,0,0) = some P737L1031S0O0.box := by decide +kernel
theorem sourceP737L1031S1O0 : source (737,1031,1,0) = some P737L1031S1O0.box := by decide +kernel
theorem sourceP737L1031S2O0 : source (737,1031,2,0) = some P737L1031S2O0.box := by decide +kernel
theorem sourceP737L1031S3O0 : source (737,1031,3,0) = some P737L1031S3O0.box := by decide +kernel
theorem sourceP737L1031S4O0 : source (737,1031,4,0) = some P737L1031S4O0.box := by decide +kernel
theorem sourceP737L1031S5O0 : source (737,1031,5,0) = some P737L1031S5O0.box := by decide +kernel
theorem sourceP737L1031S6O0 : source (737,1031,6,0) = some P737L1031S6O0.box := by decide +kernel
theorem sourceP737L1031S7O0 : source (737,1031,7,0) = some P737L1031S7O0.box := by decide +kernel
theorem sourceP737L1031S8O0 : source (737,1031,8,0) = some P737L1031S8O0.box := by decide +kernel
theorem sourceP737L1031S9O0 : source (737,1031,9,0) = some P737L1031S9O0.box := by decide +kernel
theorem sourceP737L1031S10O0 : source (737,1031,10,0) = some P737L1031S10O0.box := by decide +kernel
theorem sourceP737L1031S11O0 : source (737,1031,11,0) = some P737L1031S11O0.box := by decide +kernel
theorem sourceP737L1031S12O0 : source (737,1031,12,0) = some P737L1031S12O0.box := by decide +kernel
theorem sourceP737L1031S13O0 : source (737,1031,13,0) = some P737L1031S13O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (737,1027,7,0) ∨ k = (737,1027,8,0) ∨ k = (737,1031,0,0) ∨ k = (737,1031,1,0) ∨ k = (737,1031,2,0) ∨ k = (737,1031,3,0) ∨ k = (737,1031,4,0) ∨ k = (737,1031,5,0) ∨ k = (737,1031,6,0) ∨ k = (737,1031,7,0) ∨ k = (737,1031,8,0) ∨ k = (737,1031,9,0) ∨ k = (737,1031,10,0) ∨ k = (737,1031,11,0) ∨ k = (737,1031,12,0) ∨ k = (737,1031,13,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0737.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P737L1027S7O0.box = b := Option.some.inj (sourceP737L1027S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0737Block0003.rowP737L1027S7O0 p w inside
  · subst k
    have same : P737L1027S8O0.box = b := Option.some.inj (sourceP737L1027S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0737Block0003.rowP737L1027S8O0 p w inside
  · subst k
    have same : P737L1031S0O0.box = b := Option.some.inj (sourceP737L1031S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0737Block0003.rowP737L1031S0O0 p w inside
  · subst k
    have same : P737L1031S1O0.box = b := Option.some.inj (sourceP737L1031S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0737Block0003.rowP737L1031S1O0 p w inside
  · subst k
    have same : P737L1031S2O0.box = b := Option.some.inj (sourceP737L1031S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0737Block0003.rowP737L1031S2O0 p w inside
  · subst k
    have same : P737L1031S3O0.box = b := Option.some.inj (sourceP737L1031S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0737Block0003.rowP737L1031S3O0 p w inside
  · subst k
    have same : P737L1031S4O0.box = b := Option.some.inj (sourceP737L1031S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0737Block0003.rowP737L1031S4O0 p w inside
  · subst k
    have same : P737L1031S5O0.box = b := Option.some.inj (sourceP737L1031S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0737Block0003.rowP737L1031S5O0 p w inside
  · subst k
    have same : P737L1031S6O0.box = b := Option.some.inj (sourceP737L1031S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0737Block0003.rowP737L1031S6O0 p w inside
  · subst k
    have same : P737L1031S7O0.box = b := Option.some.inj (sourceP737L1031S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0737Block0003.rowP737L1031S7O0 p w inside
  · subst k
    have same : P737L1031S8O0.box = b := Option.some.inj (sourceP737L1031S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0737Block0003.rowP737L1031S8O0 p w inside
  · subst k
    have same : P737L1031S9O0.box = b := Option.some.inj (sourceP737L1031S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0737Block0003.rowP737L1031S9O0 p w inside
  · subst k
    have same : P737L1031S10O0.box = b := Option.some.inj (sourceP737L1031S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0737Block0003.rowP737L1031S10O0 p w inside
  · subst k
    have same : P737L1031S11O0.box = b := Option.some.inj (sourceP737L1031S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0737Block0003.rowP737L1031S11O0 p w inside
  · subst k
    have same : P737L1031S12O0.box = b := Option.some.inj (sourceP737L1031S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0737Block0003.rowP737L1031S12O0 p w inside
  · subst k
    have same : P737L1031S13O0.box = b := Option.some.inj (sourceP737L1031S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0737Block0003.rowP737L1031S13O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0737Block0003
