import Cloud.Route.Crop.AppliedLinksPart0737Block0001
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0737Block0001
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((737,669,0,0),P737L669S0O0.box),((737,679,0,0),P737L679S0O0.box),((737,679,1,0),P737L679S1O0.box),((737,684,0,0),P737L684S0O0.box),((737,759,0,0),P737L759S0O0.box),((737,759,1,0),P737L759S1O0.box),((737,759,7,0),P737L759S7O0.box),((737,759,8,0),P737L759S8O0.box),((737,759,9,0),P737L759S9O0.box),((737,759,10,0),P737L759S10O0.box),((737,1016,0,0),P737L1016S0O0.box),((737,1026,0,0),P737L1026S0O0.box),((737,1026,1,0),P737L1026S1O0.box),((737,1026,2,0),P737L1026S2O0.box),((737,1026,3,0),P737L1026S3O0.box),((737,1026,4,0),P737L1026S4O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP737L669S0O0 : source (737,669,0,0) = some P737L669S0O0.box := by decide +kernel
theorem sourceP737L679S0O0 : source (737,679,0,0) = some P737L679S0O0.box := by decide +kernel
theorem sourceP737L679S1O0 : source (737,679,1,0) = some P737L679S1O0.box := by decide +kernel
theorem sourceP737L684S0O0 : source (737,684,0,0) = some P737L684S0O0.box := by decide +kernel
theorem sourceP737L759S0O0 : source (737,759,0,0) = some P737L759S0O0.box := by decide +kernel
theorem sourceP737L759S1O0 : source (737,759,1,0) = some P737L759S1O0.box := by decide +kernel
theorem sourceP737L759S7O0 : source (737,759,7,0) = some P737L759S7O0.box := by decide +kernel
theorem sourceP737L759S8O0 : source (737,759,8,0) = some P737L759S8O0.box := by decide +kernel
theorem sourceP737L759S9O0 : source (737,759,9,0) = some P737L759S9O0.box := by decide +kernel
theorem sourceP737L759S10O0 : source (737,759,10,0) = some P737L759S10O0.box := by decide +kernel
theorem sourceP737L1016S0O0 : source (737,1016,0,0) = some P737L1016S0O0.box := by decide +kernel
theorem sourceP737L1026S0O0 : source (737,1026,0,0) = some P737L1026S0O0.box := by decide +kernel
theorem sourceP737L1026S1O0 : source (737,1026,1,0) = some P737L1026S1O0.box := by decide +kernel
theorem sourceP737L1026S2O0 : source (737,1026,2,0) = some P737L1026S2O0.box := by decide +kernel
theorem sourceP737L1026S3O0 : source (737,1026,3,0) = some P737L1026S3O0.box := by decide +kernel
theorem sourceP737L1026S4O0 : source (737,1026,4,0) = some P737L1026S4O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (737,669,0,0) ∨ k = (737,679,0,0) ∨ k = (737,679,1,0) ∨ k = (737,684,0,0) ∨ k = (737,759,0,0) ∨ k = (737,759,1,0) ∨ k = (737,759,7,0) ∨ k = (737,759,8,0) ∨ k = (737,759,9,0) ∨ k = (737,759,10,0) ∨ k = (737,1016,0,0) ∨ k = (737,1026,0,0) ∨ k = (737,1026,1,0) ∨ k = (737,1026,2,0) ∨ k = (737,1026,3,0) ∨ k = (737,1026,4,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0737.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P737L669S0O0.box = b := Option.some.inj (sourceP737L669S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0737Block0001.rowP737L669S0O0 p w inside
  · subst k
    have same : P737L679S0O0.box = b := Option.some.inj (sourceP737L679S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0737Block0001.rowP737L679S0O0 p w inside
  · subst k
    have same : P737L679S1O0.box = b := Option.some.inj (sourceP737L679S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0737Block0001.rowP737L679S1O0 p w inside
  · subst k
    have same : P737L684S0O0.box = b := Option.some.inj (sourceP737L684S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0737Block0001.rowP737L684S0O0 p w inside
  · subst k
    have same : P737L759S0O0.box = b := Option.some.inj (sourceP737L759S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0737Block0001.rowP737L759S0O0 p w inside
  · subst k
    have same : P737L759S1O0.box = b := Option.some.inj (sourceP737L759S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0737Block0001.rowP737L759S1O0 p w inside
  · subst k
    have same : P737L759S7O0.box = b := Option.some.inj (sourceP737L759S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0737Block0001.rowP737L759S7O0 p w inside
  · subst k
    have same : P737L759S8O0.box = b := Option.some.inj (sourceP737L759S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0737Block0001.rowP737L759S8O0 p w inside
  · subst k
    have same : P737L759S9O0.box = b := Option.some.inj (sourceP737L759S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0737Block0001.rowP737L759S9O0 p w inside
  · subst k
    have same : P737L759S10O0.box = b := Option.some.inj (sourceP737L759S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0737Block0001.rowP737L759S10O0 p w inside
  · subst k
    have same : P737L1016S0O0.box = b := Option.some.inj (sourceP737L1016S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0737Block0001.rowP737L1016S0O0 p w inside
  · subst k
    have same : P737L1026S0O0.box = b := Option.some.inj (sourceP737L1026S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0737Block0001.rowP737L1026S0O0 p w inside
  · subst k
    have same : P737L1026S1O0.box = b := Option.some.inj (sourceP737L1026S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0737Block0001.rowP737L1026S1O0 p w inside
  · subst k
    have same : P737L1026S2O0.box = b := Option.some.inj (sourceP737L1026S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0737Block0001.rowP737L1026S2O0 p w inside
  · subst k
    have same : P737L1026S3O0.box = b := Option.some.inj (sourceP737L1026S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0737Block0001.rowP737L1026S3O0 p w inside
  · subst k
    have same : P737L1026S4O0.box = b := Option.some.inj (sourceP737L1026S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0737Block0001.rowP737L1026S4O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0737Block0001
