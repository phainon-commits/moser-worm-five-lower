import Cloud.Route.Crop.AppliedLinksPart0737Block0000
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0737Block0000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((737,65,1,0),P737L65S1O0.box),((737,65,2,0),P737L65S2O0.box),((737,65,3,0),P737L65S3O0.box),((737,65,4,0),P737L65S4O0.box),((737,65,5,0),P737L65S5O0.box),((737,65,7,0),P737L65S7O0.box),((737,65,8,0),P737L65S8O0.box),((737,277,0,0),P737L277S0O0.box),((737,277,1,0),P737L277S1O0.box),((737,277,2,0),P737L277S2O0.box),((737,599,0,0),P737L599S0O0.box),((737,599,1,0),P737L599S1O0.box),((737,599,2,0),P737L599S2O0.box),((737,654,3,0),P737L654S3O0.box),((737,658,6,0),P737L658S6O0.box),((737,658,7,0),P737L658S7O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP737L65S1O0 : source (737,65,1,0) = some P737L65S1O0.box := by decide +kernel
theorem sourceP737L65S2O0 : source (737,65,2,0) = some P737L65S2O0.box := by decide +kernel
theorem sourceP737L65S3O0 : source (737,65,3,0) = some P737L65S3O0.box := by decide +kernel
theorem sourceP737L65S4O0 : source (737,65,4,0) = some P737L65S4O0.box := by decide +kernel
theorem sourceP737L65S5O0 : source (737,65,5,0) = some P737L65S5O0.box := by decide +kernel
theorem sourceP737L65S7O0 : source (737,65,7,0) = some P737L65S7O0.box := by decide +kernel
theorem sourceP737L65S8O0 : source (737,65,8,0) = some P737L65S8O0.box := by decide +kernel
theorem sourceP737L277S0O0 : source (737,277,0,0) = some P737L277S0O0.box := by decide +kernel
theorem sourceP737L277S1O0 : source (737,277,1,0) = some P737L277S1O0.box := by decide +kernel
theorem sourceP737L277S2O0 : source (737,277,2,0) = some P737L277S2O0.box := by decide +kernel
theorem sourceP737L599S0O0 : source (737,599,0,0) = some P737L599S0O0.box := by decide +kernel
theorem sourceP737L599S1O0 : source (737,599,1,0) = some P737L599S1O0.box := by decide +kernel
theorem sourceP737L599S2O0 : source (737,599,2,0) = some P737L599S2O0.box := by decide +kernel
theorem sourceP737L654S3O0 : source (737,654,3,0) = some P737L654S3O0.box := by decide +kernel
theorem sourceP737L658S6O0 : source (737,658,6,0) = some P737L658S6O0.box := by decide +kernel
theorem sourceP737L658S7O0 : source (737,658,7,0) = some P737L658S7O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (737,65,1,0) ∨ k = (737,65,2,0) ∨ k = (737,65,3,0) ∨ k = (737,65,4,0) ∨ k = (737,65,5,0) ∨ k = (737,65,7,0) ∨ k = (737,65,8,0) ∨ k = (737,277,0,0) ∨ k = (737,277,1,0) ∨ k = (737,277,2,0) ∨ k = (737,599,0,0) ∨ k = (737,599,1,0) ∨ k = (737,599,2,0) ∨ k = (737,654,3,0) ∨ k = (737,658,6,0) ∨ k = (737,658,7,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0737.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P737L65S1O0.box = b := Option.some.inj (sourceP737L65S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0737Block0000.rowP737L65S1O0 p w inside
  · subst k
    have same : P737L65S2O0.box = b := Option.some.inj (sourceP737L65S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0737Block0000.rowP737L65S2O0 p w inside
  · subst k
    have same : P737L65S3O0.box = b := Option.some.inj (sourceP737L65S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0737Block0000.rowP737L65S3O0 p w inside
  · subst k
    have same : P737L65S4O0.box = b := Option.some.inj (sourceP737L65S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0737Block0000.rowP737L65S4O0 p w inside
  · subst k
    have same : P737L65S5O0.box = b := Option.some.inj (sourceP737L65S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0737Block0000.rowP737L65S5O0 p w inside
  · subst k
    have same : P737L65S7O0.box = b := Option.some.inj (sourceP737L65S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0737Block0000.rowP737L65S7O0 p w inside
  · subst k
    have same : P737L65S8O0.box = b := Option.some.inj (sourceP737L65S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0737Block0000.rowP737L65S8O0 p w inside
  · subst k
    have same : P737L277S0O0.box = b := Option.some.inj (sourceP737L277S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0737Block0000.rowP737L277S0O0 p w inside
  · subst k
    have same : P737L277S1O0.box = b := Option.some.inj (sourceP737L277S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0737Block0000.rowP737L277S1O0 p w inside
  · subst k
    have same : P737L277S2O0.box = b := Option.some.inj (sourceP737L277S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0737Block0000.rowP737L277S2O0 p w inside
  · subst k
    have same : P737L599S0O0.box = b := Option.some.inj (sourceP737L599S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0737Block0000.rowP737L599S0O0 p w inside
  · subst k
    have same : P737L599S1O0.box = b := Option.some.inj (sourceP737L599S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0737Block0000.rowP737L599S1O0 p w inside
  · subst k
    have same : P737L599S2O0.box = b := Option.some.inj (sourceP737L599S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0737Block0000.rowP737L599S2O0 p w inside
  · subst k
    have same : P737L654S3O0.box = b := Option.some.inj (sourceP737L654S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0737Block0000.rowP737L654S3O0 p w inside
  · subst k
    have same : P737L658S6O0.box = b := Option.some.inj (sourceP737L658S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0737Block0000.rowP737L658S6O0 p w inside
  · subst k
    have same : P737L658S7O0.box = b := Option.some.inj (sourceP737L658S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0737Block0000.rowP737L658S7O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0737Block0000
