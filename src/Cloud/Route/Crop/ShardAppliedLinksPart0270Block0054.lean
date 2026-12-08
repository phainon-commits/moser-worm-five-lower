import Cloud.Route.Crop.AppliedLinksPart0270Block0054
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0270Block0054
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((270,15650,3,0),P270L15650S3O0.box),((270,15650,5,0),P270L15650S5O0.box),((270,15807,0,0),P270L15807S0O0.box),((270,15807,1,0),P270L15807S1O0.box),((270,15846,1,0),P270L15846S1O0.box),((270,15888,0,0),P270L15888S0O0.box),((270,15888,9,0),P270L15888S9O0.box),((270,15888,10,0),P270L15888S10O0.box),((270,15888,11,0),P270L15888S11O0.box),((270,15888,12,0),P270L15888S12O0.box),((270,15888,13,0),P270L15888S13O0.box),((270,15888,14,0),P270L15888S14O0.box),((270,15888,19,0),P270L15888S19O0.box),((270,15888,20,0),P270L15888S20O0.box),((270,15888,26,0),P270L15888S26O0.box),((270,15888,27,0),P270L15888S27O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP270L15650S3O0 : source (270,15650,3,0) = some P270L15650S3O0.box := by decide +kernel
theorem sourceP270L15650S5O0 : source (270,15650,5,0) = some P270L15650S5O0.box := by decide +kernel
theorem sourceP270L15807S0O0 : source (270,15807,0,0) = some P270L15807S0O0.box := by decide +kernel
theorem sourceP270L15807S1O0 : source (270,15807,1,0) = some P270L15807S1O0.box := by decide +kernel
theorem sourceP270L15846S1O0 : source (270,15846,1,0) = some P270L15846S1O0.box := by decide +kernel
theorem sourceP270L15888S0O0 : source (270,15888,0,0) = some P270L15888S0O0.box := by decide +kernel
theorem sourceP270L15888S9O0 : source (270,15888,9,0) = some P270L15888S9O0.box := by decide +kernel
theorem sourceP270L15888S10O0 : source (270,15888,10,0) = some P270L15888S10O0.box := by decide +kernel
theorem sourceP270L15888S11O0 : source (270,15888,11,0) = some P270L15888S11O0.box := by decide +kernel
theorem sourceP270L15888S12O0 : source (270,15888,12,0) = some P270L15888S12O0.box := by decide +kernel
theorem sourceP270L15888S13O0 : source (270,15888,13,0) = some P270L15888S13O0.box := by decide +kernel
theorem sourceP270L15888S14O0 : source (270,15888,14,0) = some P270L15888S14O0.box := by decide +kernel
theorem sourceP270L15888S19O0 : source (270,15888,19,0) = some P270L15888S19O0.box := by decide +kernel
theorem sourceP270L15888S20O0 : source (270,15888,20,0) = some P270L15888S20O0.box := by decide +kernel
theorem sourceP270L15888S26O0 : source (270,15888,26,0) = some P270L15888S26O0.box := by decide +kernel
theorem sourceP270L15888S27O0 : source (270,15888,27,0) = some P270L15888S27O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (270,15650,3,0) ∨ k = (270,15650,5,0) ∨ k = (270,15807,0,0) ∨ k = (270,15807,1,0) ∨ k = (270,15846,1,0) ∨ k = (270,15888,0,0) ∨ k = (270,15888,9,0) ∨ k = (270,15888,10,0) ∨ k = (270,15888,11,0) ∨ k = (270,15888,12,0) ∨ k = (270,15888,13,0) ∨ k = (270,15888,14,0) ∨ k = (270,15888,19,0) ∨ k = (270,15888,20,0) ∨ k = (270,15888,26,0) ∨ k = (270,15888,27,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0270.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P270L15650S3O0.box = b := Option.some.inj (sourceP270L15650S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0054.rowP270L15650S3O0 p w inside
  · subst k
    have same : P270L15650S5O0.box = b := Option.some.inj (sourceP270L15650S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0054.rowP270L15650S5O0 p w inside
  · subst k
    have same : P270L15807S0O0.box = b := Option.some.inj (sourceP270L15807S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0054.rowP270L15807S0O0 p w inside
  · subst k
    have same : P270L15807S1O0.box = b := Option.some.inj (sourceP270L15807S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0054.rowP270L15807S1O0 p w inside
  · subst k
    have same : P270L15846S1O0.box = b := Option.some.inj (sourceP270L15846S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0054.rowP270L15846S1O0 p w inside
  · subst k
    have same : P270L15888S0O0.box = b := Option.some.inj (sourceP270L15888S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0054.rowP270L15888S0O0 p w inside
  · subst k
    have same : P270L15888S9O0.box = b := Option.some.inj (sourceP270L15888S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0054.rowP270L15888S9O0 p w inside
  · subst k
    have same : P270L15888S10O0.box = b := Option.some.inj (sourceP270L15888S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0054.rowP270L15888S10O0 p w inside
  · subst k
    have same : P270L15888S11O0.box = b := Option.some.inj (sourceP270L15888S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0054.rowP270L15888S11O0 p w inside
  · subst k
    have same : P270L15888S12O0.box = b := Option.some.inj (sourceP270L15888S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0054.rowP270L15888S12O0 p w inside
  · subst k
    have same : P270L15888S13O0.box = b := Option.some.inj (sourceP270L15888S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0054.rowP270L15888S13O0 p w inside
  · subst k
    have same : P270L15888S14O0.box = b := Option.some.inj (sourceP270L15888S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0054.rowP270L15888S14O0 p w inside
  · subst k
    have same : P270L15888S19O0.box = b := Option.some.inj (sourceP270L15888S19O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0054.rowP270L15888S19O0 p w inside
  · subst k
    have same : P270L15888S20O0.box = b := Option.some.inj (sourceP270L15888S20O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0054.rowP270L15888S20O0 p w inside
  · subst k
    have same : P270L15888S26O0.box = b := Option.some.inj (sourceP270L15888S26O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0054.rowP270L15888S26O0 p w inside
  · subst k
    have same : P270L15888S27O0.box = b := Option.some.inj (sourceP270L15888S27O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0054.rowP270L15888S27O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0270Block0054
