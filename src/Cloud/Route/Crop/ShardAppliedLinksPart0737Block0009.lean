import Cloud.Route.Crop.AppliedLinksPart0737Block0009
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0737Block0009
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((737,1237,9,0),P737L1237S9O0.box),((737,1284,0,0),P737L1284S0O0.box),((737,1284,1,0),P737L1284S1O0.box),((737,1284,10,0),P737L1284S10O0.box),((737,1284,18,0),P737L1284S18O0.box),((737,1284,19,0),P737L1284S19O0.box),((737,1316,0,0),P737L1316S0O0.box),((737,1523,0,0),P737L1523S0O0.box),((737,1570,2,0),P737L1570S2O0.box),((737,1578,1,0),P737L1578S1O0.box),((737,1578,2,0),P737L1578S2O0.box),((737,1663,0,0),P737L1663S0O0.box),((737,1780,0,0),P737L1780S0O0.box),((737,1780,1,0),P737L1780S1O0.box),((737,1780,3,0),P737L1780S3O0.box),((737,1784,0,0),P737L1784S0O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP737L1237S9O0 : source (737,1237,9,0) = some P737L1237S9O0.box := by decide +kernel
theorem sourceP737L1284S0O0 : source (737,1284,0,0) = some P737L1284S0O0.box := by decide +kernel
theorem sourceP737L1284S1O0 : source (737,1284,1,0) = some P737L1284S1O0.box := by decide +kernel
theorem sourceP737L1284S10O0 : source (737,1284,10,0) = some P737L1284S10O0.box := by decide +kernel
theorem sourceP737L1284S18O0 : source (737,1284,18,0) = some P737L1284S18O0.box := by decide +kernel
theorem sourceP737L1284S19O0 : source (737,1284,19,0) = some P737L1284S19O0.box := by decide +kernel
theorem sourceP737L1316S0O0 : source (737,1316,0,0) = some P737L1316S0O0.box := by decide +kernel
theorem sourceP737L1523S0O0 : source (737,1523,0,0) = some P737L1523S0O0.box := by decide +kernel
theorem sourceP737L1570S2O0 : source (737,1570,2,0) = some P737L1570S2O0.box := by decide +kernel
theorem sourceP737L1578S1O0 : source (737,1578,1,0) = some P737L1578S1O0.box := by decide +kernel
theorem sourceP737L1578S2O0 : source (737,1578,2,0) = some P737L1578S2O0.box := by decide +kernel
theorem sourceP737L1663S0O0 : source (737,1663,0,0) = some P737L1663S0O0.box := by decide +kernel
theorem sourceP737L1780S0O0 : source (737,1780,0,0) = some P737L1780S0O0.box := by decide +kernel
theorem sourceP737L1780S1O0 : source (737,1780,1,0) = some P737L1780S1O0.box := by decide +kernel
theorem sourceP737L1780S3O0 : source (737,1780,3,0) = some P737L1780S3O0.box := by decide +kernel
theorem sourceP737L1784S0O0 : source (737,1784,0,0) = some P737L1784S0O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (737,1237,9,0) ∨ k = (737,1284,0,0) ∨ k = (737,1284,1,0) ∨ k = (737,1284,10,0) ∨ k = (737,1284,18,0) ∨ k = (737,1284,19,0) ∨ k = (737,1316,0,0) ∨ k = (737,1523,0,0) ∨ k = (737,1570,2,0) ∨ k = (737,1578,1,0) ∨ k = (737,1578,2,0) ∨ k = (737,1663,0,0) ∨ k = (737,1780,0,0) ∨ k = (737,1780,1,0) ∨ k = (737,1780,3,0) ∨ k = (737,1784,0,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0737.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P737L1237S9O0.box = b := Option.some.inj (sourceP737L1237S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0737Block0009.rowP737L1237S9O0 p w inside
  · subst k
    have same : P737L1284S0O0.box = b := Option.some.inj (sourceP737L1284S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0737Block0009.rowP737L1284S0O0 p w inside
  · subst k
    have same : P737L1284S1O0.box = b := Option.some.inj (sourceP737L1284S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0737Block0009.rowP737L1284S1O0 p w inside
  · subst k
    have same : P737L1284S10O0.box = b := Option.some.inj (sourceP737L1284S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0737Block0009.rowP737L1284S10O0 p w inside
  · subst k
    have same : P737L1284S18O0.box = b := Option.some.inj (sourceP737L1284S18O0.symm.trans found)
    subst b
    exact AppliedLinksPart0737Block0009.rowP737L1284S18O0 p w inside
  · subst k
    have same : P737L1284S19O0.box = b := Option.some.inj (sourceP737L1284S19O0.symm.trans found)
    subst b
    exact AppliedLinksPart0737Block0009.rowP737L1284S19O0 p w inside
  · subst k
    have same : P737L1316S0O0.box = b := Option.some.inj (sourceP737L1316S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0737Block0009.rowP737L1316S0O0 p w inside
  · subst k
    have same : P737L1523S0O0.box = b := Option.some.inj (sourceP737L1523S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0737Block0009.rowP737L1523S0O0 p w inside
  · subst k
    have same : P737L1570S2O0.box = b := Option.some.inj (sourceP737L1570S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0737Block0009.rowP737L1570S2O0 p w inside
  · subst k
    have same : P737L1578S1O0.box = b := Option.some.inj (sourceP737L1578S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0737Block0009.rowP737L1578S1O0 p w inside
  · subst k
    have same : P737L1578S2O0.box = b := Option.some.inj (sourceP737L1578S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0737Block0009.rowP737L1578S2O0 p w inside
  · subst k
    have same : P737L1663S0O0.box = b := Option.some.inj (sourceP737L1663S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0737Block0009.rowP737L1663S0O0 p w inside
  · subst k
    have same : P737L1780S0O0.box = b := Option.some.inj (sourceP737L1780S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0737Block0009.rowP737L1780S0O0 p w inside
  · subst k
    have same : P737L1780S1O0.box = b := Option.some.inj (sourceP737L1780S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0737Block0009.rowP737L1780S1O0 p w inside
  · subst k
    have same : P737L1780S3O0.box = b := Option.some.inj (sourceP737L1780S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0737Block0009.rowP737L1780S3O0 p w inside
  · subst k
    have same : P737L1784S0O0.box = b := Option.some.inj (sourceP737L1784S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0737Block0009.rowP737L1784S0O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0737Block0009
