import Cloud.Route.Crop.AppliedLinksPart0737Block0010
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0737Block0010
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((737,1816,0,0),P737L1816S0O0.box),((737,1859,2,0),P737L1859S2O0.box),((737,1859,3,0),P737L1859S3O0.box),((737,1859,6,0),P737L1859S6O0.box),((737,1903,0,0),P737L1903S0O0.box),((737,1903,2,0),P737L1903S2O0.box),((737,1903,3,0),P737L1903S3O0.box),((737,1983,0,0),P737L1983S0O0.box),((737,2143,0,0),P737L2143S0O0.box),((737,2512,0,0),P737L2512S0O0.box),((737,2512,1,0),P737L2512S1O0.box),((737,2512,2,0),P737L2512S2O0.box),((737,2512,3,0),P737L2512S3O0.box),((737,2512,4,0),P737L2512S4O0.box),((737,2512,5,0),P737L2512S5O0.box),((737,2512,6,0),P737L2512S6O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP737L1816S0O0 : source (737,1816,0,0) = some P737L1816S0O0.box := by decide +kernel
theorem sourceP737L1859S2O0 : source (737,1859,2,0) = some P737L1859S2O0.box := by decide +kernel
theorem sourceP737L1859S3O0 : source (737,1859,3,0) = some P737L1859S3O0.box := by decide +kernel
theorem sourceP737L1859S6O0 : source (737,1859,6,0) = some P737L1859S6O0.box := by decide +kernel
theorem sourceP737L1903S0O0 : source (737,1903,0,0) = some P737L1903S0O0.box := by decide +kernel
theorem sourceP737L1903S2O0 : source (737,1903,2,0) = some P737L1903S2O0.box := by decide +kernel
theorem sourceP737L1903S3O0 : source (737,1903,3,0) = some P737L1903S3O0.box := by decide +kernel
theorem sourceP737L1983S0O0 : source (737,1983,0,0) = some P737L1983S0O0.box := by decide +kernel
theorem sourceP737L2143S0O0 : source (737,2143,0,0) = some P737L2143S0O0.box := by decide +kernel
theorem sourceP737L2512S0O0 : source (737,2512,0,0) = some P737L2512S0O0.box := by decide +kernel
theorem sourceP737L2512S1O0 : source (737,2512,1,0) = some P737L2512S1O0.box := by decide +kernel
theorem sourceP737L2512S2O0 : source (737,2512,2,0) = some P737L2512S2O0.box := by decide +kernel
theorem sourceP737L2512S3O0 : source (737,2512,3,0) = some P737L2512S3O0.box := by decide +kernel
theorem sourceP737L2512S4O0 : source (737,2512,4,0) = some P737L2512S4O0.box := by decide +kernel
theorem sourceP737L2512S5O0 : source (737,2512,5,0) = some P737L2512S5O0.box := by decide +kernel
theorem sourceP737L2512S6O0 : source (737,2512,6,0) = some P737L2512S6O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (737,1816,0,0) ∨ k = (737,1859,2,0) ∨ k = (737,1859,3,0) ∨ k = (737,1859,6,0) ∨ k = (737,1903,0,0) ∨ k = (737,1903,2,0) ∨ k = (737,1903,3,0) ∨ k = (737,1983,0,0) ∨ k = (737,2143,0,0) ∨ k = (737,2512,0,0) ∨ k = (737,2512,1,0) ∨ k = (737,2512,2,0) ∨ k = (737,2512,3,0) ∨ k = (737,2512,4,0) ∨ k = (737,2512,5,0) ∨ k = (737,2512,6,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0737.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P737L1816S0O0.box = b := Option.some.inj (sourceP737L1816S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0737Block0010.rowP737L1816S0O0 p w inside
  · subst k
    have same : P737L1859S2O0.box = b := Option.some.inj (sourceP737L1859S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0737Block0010.rowP737L1859S2O0 p w inside
  · subst k
    have same : P737L1859S3O0.box = b := Option.some.inj (sourceP737L1859S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0737Block0010.rowP737L1859S3O0 p w inside
  · subst k
    have same : P737L1859S6O0.box = b := Option.some.inj (sourceP737L1859S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0737Block0010.rowP737L1859S6O0 p w inside
  · subst k
    have same : P737L1903S0O0.box = b := Option.some.inj (sourceP737L1903S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0737Block0010.rowP737L1903S0O0 p w inside
  · subst k
    have same : P737L1903S2O0.box = b := Option.some.inj (sourceP737L1903S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0737Block0010.rowP737L1903S2O0 p w inside
  · subst k
    have same : P737L1903S3O0.box = b := Option.some.inj (sourceP737L1903S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0737Block0010.rowP737L1903S3O0 p w inside
  · subst k
    have same : P737L1983S0O0.box = b := Option.some.inj (sourceP737L1983S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0737Block0010.rowP737L1983S0O0 p w inside
  · subst k
    have same : P737L2143S0O0.box = b := Option.some.inj (sourceP737L2143S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0737Block0010.rowP737L2143S0O0 p w inside
  · subst k
    have same : P737L2512S0O0.box = b := Option.some.inj (sourceP737L2512S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0737Block0010.rowP737L2512S0O0 p w inside
  · subst k
    have same : P737L2512S1O0.box = b := Option.some.inj (sourceP737L2512S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0737Block0010.rowP737L2512S1O0 p w inside
  · subst k
    have same : P737L2512S2O0.box = b := Option.some.inj (sourceP737L2512S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0737Block0010.rowP737L2512S2O0 p w inside
  · subst k
    have same : P737L2512S3O0.box = b := Option.some.inj (sourceP737L2512S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0737Block0010.rowP737L2512S3O0 p w inside
  · subst k
    have same : P737L2512S4O0.box = b := Option.some.inj (sourceP737L2512S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0737Block0010.rowP737L2512S4O0 p w inside
  · subst k
    have same : P737L2512S5O0.box = b := Option.some.inj (sourceP737L2512S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0737Block0010.rowP737L2512S5O0 p w inside
  · subst k
    have same : P737L2512S6O0.box = b := Option.some.inj (sourceP737L2512S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0737Block0010.rowP737L2512S6O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0737Block0010
