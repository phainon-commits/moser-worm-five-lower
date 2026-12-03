import Cloud.Route.Crop.AppliedLinksPart0737Block0011
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0737Block0011
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((737,2512,7,0),P737L2512S7O0.box),((737,2512,8,0),P737L2512S8O0.box),((737,2512,9,0),P737L2512S9O0.box),((737,2512,10,0),P737L2512S10O0.box),((737,2512,11,0),P737L2512S11O0.box),((737,2512,12,0),P737L2512S12O0.box),((737,2512,13,0),P737L2512S13O0.box),((737,2543,0,0),P737L2543S0O0.box),((737,2543,1,0),P737L2543S1O0.box),((737,2543,2,0),P737L2543S2O0.box),((737,2543,3,0),P737L2543S3O0.box),((737,2543,4,0),P737L2543S4O0.box),((737,2543,5,0),P737L2543S5O0.box),((737,2543,6,0),P737L2543S6O0.box),((737,2543,7,0),P737L2543S7O0.box),((737,2543,8,0),P737L2543S8O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP737L2512S7O0 : source (737,2512,7,0) = some P737L2512S7O0.box := by decide +kernel
theorem sourceP737L2512S8O0 : source (737,2512,8,0) = some P737L2512S8O0.box := by decide +kernel
theorem sourceP737L2512S9O0 : source (737,2512,9,0) = some P737L2512S9O0.box := by decide +kernel
theorem sourceP737L2512S10O0 : source (737,2512,10,0) = some P737L2512S10O0.box := by decide +kernel
theorem sourceP737L2512S11O0 : source (737,2512,11,0) = some P737L2512S11O0.box := by decide +kernel
theorem sourceP737L2512S12O0 : source (737,2512,12,0) = some P737L2512S12O0.box := by decide +kernel
theorem sourceP737L2512S13O0 : source (737,2512,13,0) = some P737L2512S13O0.box := by decide +kernel
theorem sourceP737L2543S0O0 : source (737,2543,0,0) = some P737L2543S0O0.box := by decide +kernel
theorem sourceP737L2543S1O0 : source (737,2543,1,0) = some P737L2543S1O0.box := by decide +kernel
theorem sourceP737L2543S2O0 : source (737,2543,2,0) = some P737L2543S2O0.box := by decide +kernel
theorem sourceP737L2543S3O0 : source (737,2543,3,0) = some P737L2543S3O0.box := by decide +kernel
theorem sourceP737L2543S4O0 : source (737,2543,4,0) = some P737L2543S4O0.box := by decide +kernel
theorem sourceP737L2543S5O0 : source (737,2543,5,0) = some P737L2543S5O0.box := by decide +kernel
theorem sourceP737L2543S6O0 : source (737,2543,6,0) = some P737L2543S6O0.box := by decide +kernel
theorem sourceP737L2543S7O0 : source (737,2543,7,0) = some P737L2543S7O0.box := by decide +kernel
theorem sourceP737L2543S8O0 : source (737,2543,8,0) = some P737L2543S8O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (737,2512,7,0) ∨ k = (737,2512,8,0) ∨ k = (737,2512,9,0) ∨ k = (737,2512,10,0) ∨ k = (737,2512,11,0) ∨ k = (737,2512,12,0) ∨ k = (737,2512,13,0) ∨ k = (737,2543,0,0) ∨ k = (737,2543,1,0) ∨ k = (737,2543,2,0) ∨ k = (737,2543,3,0) ∨ k = (737,2543,4,0) ∨ k = (737,2543,5,0) ∨ k = (737,2543,6,0) ∨ k = (737,2543,7,0) ∨ k = (737,2543,8,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0737.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P737L2512S7O0.box = b := Option.some.inj (sourceP737L2512S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0737Block0011.rowP737L2512S7O0 p w inside
  · subst k
    have same : P737L2512S8O0.box = b := Option.some.inj (sourceP737L2512S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0737Block0011.rowP737L2512S8O0 p w inside
  · subst k
    have same : P737L2512S9O0.box = b := Option.some.inj (sourceP737L2512S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0737Block0011.rowP737L2512S9O0 p w inside
  · subst k
    have same : P737L2512S10O0.box = b := Option.some.inj (sourceP737L2512S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0737Block0011.rowP737L2512S10O0 p w inside
  · subst k
    have same : P737L2512S11O0.box = b := Option.some.inj (sourceP737L2512S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0737Block0011.rowP737L2512S11O0 p w inside
  · subst k
    have same : P737L2512S12O0.box = b := Option.some.inj (sourceP737L2512S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0737Block0011.rowP737L2512S12O0 p w inside
  · subst k
    have same : P737L2512S13O0.box = b := Option.some.inj (sourceP737L2512S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0737Block0011.rowP737L2512S13O0 p w inside
  · subst k
    have same : P737L2543S0O0.box = b := Option.some.inj (sourceP737L2543S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0737Block0011.rowP737L2543S0O0 p w inside
  · subst k
    have same : P737L2543S1O0.box = b := Option.some.inj (sourceP737L2543S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0737Block0011.rowP737L2543S1O0 p w inside
  · subst k
    have same : P737L2543S2O0.box = b := Option.some.inj (sourceP737L2543S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0737Block0011.rowP737L2543S2O0 p w inside
  · subst k
    have same : P737L2543S3O0.box = b := Option.some.inj (sourceP737L2543S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0737Block0011.rowP737L2543S3O0 p w inside
  · subst k
    have same : P737L2543S4O0.box = b := Option.some.inj (sourceP737L2543S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0737Block0011.rowP737L2543S4O0 p w inside
  · subst k
    have same : P737L2543S5O0.box = b := Option.some.inj (sourceP737L2543S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0737Block0011.rowP737L2543S5O0 p w inside
  · subst k
    have same : P737L2543S6O0.box = b := Option.some.inj (sourceP737L2543S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0737Block0011.rowP737L2543S6O0 p w inside
  · subst k
    have same : P737L2543S7O0.box = b := Option.some.inj (sourceP737L2543S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0737Block0011.rowP737L2543S7O0 p w inside
  · subst k
    have same : P737L2543S8O0.box = b := Option.some.inj (sourceP737L2543S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0737Block0011.rowP737L2543S8O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0737Block0011
