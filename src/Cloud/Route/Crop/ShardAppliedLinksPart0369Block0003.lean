import Cloud.Route.Crop.AppliedLinksPart0369Block0003
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0369Block0003
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((369,531,0,0),P369L531S0O0.box),((369,531,1,0),P369L531S1O0.box),((369,531,2,0),P369L531S2O0.box),((369,531,3,0),P369L531S3O0.box),((369,531,4,0),P369L531S4O0.box),((369,531,5,0),P369L531S5O0.box),((369,532,7,0),P369L532S7O0.box),((369,532,10,0),P369L532S10O0.box),((369,536,0,0),P369L536S0O0.box),((369,536,1,0),P369L536S1O0.box),((369,557,7,0),P369L557S7O0.box),((369,627,1,0),P369L627S1O0.box),((369,627,2,0),P369L627S2O0.box),((369,651,0,0),P369L651S0O0.box),((369,651,1,0),P369L651S1O0.box),((369,651,4,0),P369L651S4O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP369L531S0O0 : source (369,531,0,0) = some P369L531S0O0.box := by decide +kernel
theorem sourceP369L531S1O0 : source (369,531,1,0) = some P369L531S1O0.box := by decide +kernel
theorem sourceP369L531S2O0 : source (369,531,2,0) = some P369L531S2O0.box := by decide +kernel
theorem sourceP369L531S3O0 : source (369,531,3,0) = some P369L531S3O0.box := by decide +kernel
theorem sourceP369L531S4O0 : source (369,531,4,0) = some P369L531S4O0.box := by decide +kernel
theorem sourceP369L531S5O0 : source (369,531,5,0) = some P369L531S5O0.box := by decide +kernel
theorem sourceP369L532S7O0 : source (369,532,7,0) = some P369L532S7O0.box := by decide +kernel
theorem sourceP369L532S10O0 : source (369,532,10,0) = some P369L532S10O0.box := by decide +kernel
theorem sourceP369L536S0O0 : source (369,536,0,0) = some P369L536S0O0.box := by decide +kernel
theorem sourceP369L536S1O0 : source (369,536,1,0) = some P369L536S1O0.box := by decide +kernel
theorem sourceP369L557S7O0 : source (369,557,7,0) = some P369L557S7O0.box := by decide +kernel
theorem sourceP369L627S1O0 : source (369,627,1,0) = some P369L627S1O0.box := by decide +kernel
theorem sourceP369L627S2O0 : source (369,627,2,0) = some P369L627S2O0.box := by decide +kernel
theorem sourceP369L651S0O0 : source (369,651,0,0) = some P369L651S0O0.box := by decide +kernel
theorem sourceP369L651S1O0 : source (369,651,1,0) = some P369L651S1O0.box := by decide +kernel
theorem sourceP369L651S4O0 : source (369,651,4,0) = some P369L651S4O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (369,531,0,0) ∨ k = (369,531,1,0) ∨ k = (369,531,2,0) ∨ k = (369,531,3,0) ∨ k = (369,531,4,0) ∨ k = (369,531,5,0) ∨ k = (369,532,7,0) ∨ k = (369,532,10,0) ∨ k = (369,536,0,0) ∨ k = (369,536,1,0) ∨ k = (369,557,7,0) ∨ k = (369,627,1,0) ∨ k = (369,627,2,0) ∨ k = (369,651,0,0) ∨ k = (369,651,1,0) ∨ k = (369,651,4,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0369.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P369L531S0O0.box = b := Option.some.inj (sourceP369L531S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0003.rowP369L531S0O0 p w inside
  · subst k
    have same : P369L531S1O0.box = b := Option.some.inj (sourceP369L531S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0003.rowP369L531S1O0 p w inside
  · subst k
    have same : P369L531S2O0.box = b := Option.some.inj (sourceP369L531S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0003.rowP369L531S2O0 p w inside
  · subst k
    have same : P369L531S3O0.box = b := Option.some.inj (sourceP369L531S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0003.rowP369L531S3O0 p w inside
  · subst k
    have same : P369L531S4O0.box = b := Option.some.inj (sourceP369L531S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0003.rowP369L531S4O0 p w inside
  · subst k
    have same : P369L531S5O0.box = b := Option.some.inj (sourceP369L531S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0003.rowP369L531S5O0 p w inside
  · subst k
    have same : P369L532S7O0.box = b := Option.some.inj (sourceP369L532S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0003.rowP369L532S7O0 p w inside
  · subst k
    have same : P369L532S10O0.box = b := Option.some.inj (sourceP369L532S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0003.rowP369L532S10O0 p w inside
  · subst k
    have same : P369L536S0O0.box = b := Option.some.inj (sourceP369L536S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0003.rowP369L536S0O0 p w inside
  · subst k
    have same : P369L536S1O0.box = b := Option.some.inj (sourceP369L536S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0003.rowP369L536S1O0 p w inside
  · subst k
    have same : P369L557S7O0.box = b := Option.some.inj (sourceP369L557S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0003.rowP369L557S7O0 p w inside
  · subst k
    have same : P369L627S1O0.box = b := Option.some.inj (sourceP369L627S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0003.rowP369L627S1O0 p w inside
  · subst k
    have same : P369L627S2O0.box = b := Option.some.inj (sourceP369L627S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0003.rowP369L627S2O0 p w inside
  · subst k
    have same : P369L651S0O0.box = b := Option.some.inj (sourceP369L651S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0003.rowP369L651S0O0 p w inside
  · subst k
    have same : P369L651S1O0.box = b := Option.some.inj (sourceP369L651S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0003.rowP369L651S1O0 p w inside
  · subst k
    have same : P369L651S4O0.box = b := Option.some.inj (sourceP369L651S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0003.rowP369L651S4O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0369Block0003
