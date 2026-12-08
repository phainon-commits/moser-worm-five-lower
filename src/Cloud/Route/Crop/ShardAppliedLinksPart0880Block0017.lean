import Cloud.Route.Crop.AppliedLinksPart0880Block0017
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0880Block0017
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((880,11881,10,0),P880L11881S10O0.box),((880,11891,1,0),P880L11891S1O0.box),((880,11902,0,0),P880L11902S0O0.box),((880,11927,4,0),P880L11927S4O0.box),((880,11927,15,0),P880L11927S15O0.box),((880,11970,0,0),P880L11970S0O0.box),((880,11971,0,0),P880L11971S0O0.box),((880,11982,0,0),P880L11982S0O0.box),((880,12012,0,0),P880L12012S0O0.box),((880,12092,2,0),P880L12092S2O0.box),((880,12093,5,0),P880L12093S5O0.box),((880,12112,5,0),P880L12112S5O0.box),((880,12152,0,0),P880L12152S0O0.box),((880,12208,0,0),P880L12208S0O0.box),((880,12208,1,0),P880L12208S1O0.box),((880,12209,9,0),P880L12209S9O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP880L11881S10O0 : source (880,11881,10,0) = some P880L11881S10O0.box := by decide +kernel
theorem sourceP880L11891S1O0 : source (880,11891,1,0) = some P880L11891S1O0.box := by decide +kernel
theorem sourceP880L11902S0O0 : source (880,11902,0,0) = some P880L11902S0O0.box := by decide +kernel
theorem sourceP880L11927S4O0 : source (880,11927,4,0) = some P880L11927S4O0.box := by decide +kernel
theorem sourceP880L11927S15O0 : source (880,11927,15,0) = some P880L11927S15O0.box := by decide +kernel
theorem sourceP880L11970S0O0 : source (880,11970,0,0) = some P880L11970S0O0.box := by decide +kernel
theorem sourceP880L11971S0O0 : source (880,11971,0,0) = some P880L11971S0O0.box := by decide +kernel
theorem sourceP880L11982S0O0 : source (880,11982,0,0) = some P880L11982S0O0.box := by decide +kernel
theorem sourceP880L12012S0O0 : source (880,12012,0,0) = some P880L12012S0O0.box := by decide +kernel
theorem sourceP880L12092S2O0 : source (880,12092,2,0) = some P880L12092S2O0.box := by decide +kernel
theorem sourceP880L12093S5O0 : source (880,12093,5,0) = some P880L12093S5O0.box := by decide +kernel
theorem sourceP880L12112S5O0 : source (880,12112,5,0) = some P880L12112S5O0.box := by decide +kernel
theorem sourceP880L12152S0O0 : source (880,12152,0,0) = some P880L12152S0O0.box := by decide +kernel
theorem sourceP880L12208S0O0 : source (880,12208,0,0) = some P880L12208S0O0.box := by decide +kernel
theorem sourceP880L12208S1O0 : source (880,12208,1,0) = some P880L12208S1O0.box := by decide +kernel
theorem sourceP880L12209S9O0 : source (880,12209,9,0) = some P880L12209S9O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (880,11881,10,0) ∨ k = (880,11891,1,0) ∨ k = (880,11902,0,0) ∨ k = (880,11927,4,0) ∨ k = (880,11927,15,0) ∨ k = (880,11970,0,0) ∨ k = (880,11971,0,0) ∨ k = (880,11982,0,0) ∨ k = (880,12012,0,0) ∨ k = (880,12092,2,0) ∨ k = (880,12093,5,0) ∨ k = (880,12112,5,0) ∨ k = (880,12152,0,0) ∨ k = (880,12208,0,0) ∨ k = (880,12208,1,0) ∨ k = (880,12209,9,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0880.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P880L11881S10O0.box = b := Option.some.inj (sourceP880L11881S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0017.rowP880L11881S10O0 p w inside
  · subst k
    have same : P880L11891S1O0.box = b := Option.some.inj (sourceP880L11891S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0017.rowP880L11891S1O0 p w inside
  · subst k
    have same : P880L11902S0O0.box = b := Option.some.inj (sourceP880L11902S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0017.rowP880L11902S0O0 p w inside
  · subst k
    have same : P880L11927S4O0.box = b := Option.some.inj (sourceP880L11927S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0017.rowP880L11927S4O0 p w inside
  · subst k
    have same : P880L11927S15O0.box = b := Option.some.inj (sourceP880L11927S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0017.rowP880L11927S15O0 p w inside
  · subst k
    have same : P880L11970S0O0.box = b := Option.some.inj (sourceP880L11970S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0017.rowP880L11970S0O0 p w inside
  · subst k
    have same : P880L11971S0O0.box = b := Option.some.inj (sourceP880L11971S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0017.rowP880L11971S0O0 p w inside
  · subst k
    have same : P880L11982S0O0.box = b := Option.some.inj (sourceP880L11982S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0017.rowP880L11982S0O0 p w inside
  · subst k
    have same : P880L12012S0O0.box = b := Option.some.inj (sourceP880L12012S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0017.rowP880L12012S0O0 p w inside
  · subst k
    have same : P880L12092S2O0.box = b := Option.some.inj (sourceP880L12092S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0017.rowP880L12092S2O0 p w inside
  · subst k
    have same : P880L12093S5O0.box = b := Option.some.inj (sourceP880L12093S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0017.rowP880L12093S5O0 p w inside
  · subst k
    have same : P880L12112S5O0.box = b := Option.some.inj (sourceP880L12112S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0017.rowP880L12112S5O0 p w inside
  · subst k
    have same : P880L12152S0O0.box = b := Option.some.inj (sourceP880L12152S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0017.rowP880L12152S0O0 p w inside
  · subst k
    have same : P880L12208S0O0.box = b := Option.some.inj (sourceP880L12208S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0017.rowP880L12208S0O0 p w inside
  · subst k
    have same : P880L12208S1O0.box = b := Option.some.inj (sourceP880L12208S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0017.rowP880L12208S1O0 p w inside
  · subst k
    have same : P880L12209S9O0.box = b := Option.some.inj (sourceP880L12209S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0017.rowP880L12209S9O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0880Block0017
