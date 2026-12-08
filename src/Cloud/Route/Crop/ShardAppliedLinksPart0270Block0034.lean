import Cloud.Route.Crop.AppliedLinksPart0270Block0034
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0270Block0034
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((270,8556,1,0),P270L8556S1O0.box),((270,8556,2,0),P270L8556S2O0.box),((270,8556,3,0),P270L8556S3O0.box),((270,8556,6,0),P270L8556S6O0.box),((270,8556,7,0),P270L8556S7O0.box),((270,8556,8,0),P270L8556S8O0.box),((270,8556,10,0),P270L8556S10O0.box),((270,8556,11,0),P270L8556S11O0.box),((270,8557,0,0),P270L8557S0O0.box),((270,8557,1,0),P270L8557S1O0.box),((270,8557,2,0),P270L8557S2O0.box),((270,8557,7,0),P270L8557S7O0.box),((270,8557,9,0),P270L8557S9O0.box),((270,8557,11,0),P270L8557S11O0.box),((270,8560,5,0),P270L8560S5O0.box),((270,8560,6,0),P270L8560S6O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP270L8556S1O0 : source (270,8556,1,0) = some P270L8556S1O0.box := by decide +kernel
theorem sourceP270L8556S2O0 : source (270,8556,2,0) = some P270L8556S2O0.box := by decide +kernel
theorem sourceP270L8556S3O0 : source (270,8556,3,0) = some P270L8556S3O0.box := by decide +kernel
theorem sourceP270L8556S6O0 : source (270,8556,6,0) = some P270L8556S6O0.box := by decide +kernel
theorem sourceP270L8556S7O0 : source (270,8556,7,0) = some P270L8556S7O0.box := by decide +kernel
theorem sourceP270L8556S8O0 : source (270,8556,8,0) = some P270L8556S8O0.box := by decide +kernel
theorem sourceP270L8556S10O0 : source (270,8556,10,0) = some P270L8556S10O0.box := by decide +kernel
theorem sourceP270L8556S11O0 : source (270,8556,11,0) = some P270L8556S11O0.box := by decide +kernel
theorem sourceP270L8557S0O0 : source (270,8557,0,0) = some P270L8557S0O0.box := by decide +kernel
theorem sourceP270L8557S1O0 : source (270,8557,1,0) = some P270L8557S1O0.box := by decide +kernel
theorem sourceP270L8557S2O0 : source (270,8557,2,0) = some P270L8557S2O0.box := by decide +kernel
theorem sourceP270L8557S7O0 : source (270,8557,7,0) = some P270L8557S7O0.box := by decide +kernel
theorem sourceP270L8557S9O0 : source (270,8557,9,0) = some P270L8557S9O0.box := by decide +kernel
theorem sourceP270L8557S11O0 : source (270,8557,11,0) = some P270L8557S11O0.box := by decide +kernel
theorem sourceP270L8560S5O0 : source (270,8560,5,0) = some P270L8560S5O0.box := by decide +kernel
theorem sourceP270L8560S6O0 : source (270,8560,6,0) = some P270L8560S6O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (270,8556,1,0) ∨ k = (270,8556,2,0) ∨ k = (270,8556,3,0) ∨ k = (270,8556,6,0) ∨ k = (270,8556,7,0) ∨ k = (270,8556,8,0) ∨ k = (270,8556,10,0) ∨ k = (270,8556,11,0) ∨ k = (270,8557,0,0) ∨ k = (270,8557,1,0) ∨ k = (270,8557,2,0) ∨ k = (270,8557,7,0) ∨ k = (270,8557,9,0) ∨ k = (270,8557,11,0) ∨ k = (270,8560,5,0) ∨ k = (270,8560,6,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0270.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P270L8556S1O0.box = b := Option.some.inj (sourceP270L8556S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0034.rowP270L8556S1O0 p w inside
  · subst k
    have same : P270L8556S2O0.box = b := Option.some.inj (sourceP270L8556S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0034.rowP270L8556S2O0 p w inside
  · subst k
    have same : P270L8556S3O0.box = b := Option.some.inj (sourceP270L8556S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0034.rowP270L8556S3O0 p w inside
  · subst k
    have same : P270L8556S6O0.box = b := Option.some.inj (sourceP270L8556S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0034.rowP270L8556S6O0 p w inside
  · subst k
    have same : P270L8556S7O0.box = b := Option.some.inj (sourceP270L8556S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0034.rowP270L8556S7O0 p w inside
  · subst k
    have same : P270L8556S8O0.box = b := Option.some.inj (sourceP270L8556S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0034.rowP270L8556S8O0 p w inside
  · subst k
    have same : P270L8556S10O0.box = b := Option.some.inj (sourceP270L8556S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0034.rowP270L8556S10O0 p w inside
  · subst k
    have same : P270L8556S11O0.box = b := Option.some.inj (sourceP270L8556S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0034.rowP270L8556S11O0 p w inside
  · subst k
    have same : P270L8557S0O0.box = b := Option.some.inj (sourceP270L8557S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0034.rowP270L8557S0O0 p w inside
  · subst k
    have same : P270L8557S1O0.box = b := Option.some.inj (sourceP270L8557S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0034.rowP270L8557S1O0 p w inside
  · subst k
    have same : P270L8557S2O0.box = b := Option.some.inj (sourceP270L8557S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0034.rowP270L8557S2O0 p w inside
  · subst k
    have same : P270L8557S7O0.box = b := Option.some.inj (sourceP270L8557S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0034.rowP270L8557S7O0 p w inside
  · subst k
    have same : P270L8557S9O0.box = b := Option.some.inj (sourceP270L8557S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0034.rowP270L8557S9O0 p w inside
  · subst k
    have same : P270L8557S11O0.box = b := Option.some.inj (sourceP270L8557S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0034.rowP270L8557S11O0 p w inside
  · subst k
    have same : P270L8560S5O0.box = b := Option.some.inj (sourceP270L8560S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0034.rowP270L8560S5O0 p w inside
  · subst k
    have same : P270L8560S6O0.box = b := Option.some.inj (sourceP270L8560S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0034.rowP270L8560S6O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0270Block0034
