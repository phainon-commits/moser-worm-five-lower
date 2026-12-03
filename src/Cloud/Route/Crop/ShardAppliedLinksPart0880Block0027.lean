import Cloud.Route.Crop.AppliedLinksPart0880Block0027
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0880Block0027
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((880,12858,5,0),P880L12858S5O0.box),((880,12960,0,0),P880L12960S0O0.box),((880,12960,1,0),P880L12960S1O0.box),((880,12987,1,0),P880L12987S1O0.box),((880,12987,2,0),P880L12987S2O0.box),((880,13024,0,0),P880L13024S0O0.box),((880,13049,0,0),P880L13049S0O0.box),((880,13075,0,0),P880L13075S0O0.box),((880,13174,0,0),P880L13174S0O0.box),((880,13201,2,0),P880L13201S2O0.box),((880,13201,3,0),P880L13201S3O0.box),((880,13250,0,0),P880L13250S0O0.box),((880,13250,2,0),P880L13250S2O0.box),((880,13286,0,0),P880L13286S0O0.box),((880,13286,1,0),P880L13286S1O0.box),((880,13376,0,0),P880L13376S0O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP880L12858S5O0 : source (880,12858,5,0) = some P880L12858S5O0.box := by decide +kernel
theorem sourceP880L12960S0O0 : source (880,12960,0,0) = some P880L12960S0O0.box := by decide +kernel
theorem sourceP880L12960S1O0 : source (880,12960,1,0) = some P880L12960S1O0.box := by decide +kernel
theorem sourceP880L12987S1O0 : source (880,12987,1,0) = some P880L12987S1O0.box := by decide +kernel
theorem sourceP880L12987S2O0 : source (880,12987,2,0) = some P880L12987S2O0.box := by decide +kernel
theorem sourceP880L13024S0O0 : source (880,13024,0,0) = some P880L13024S0O0.box := by decide +kernel
theorem sourceP880L13049S0O0 : source (880,13049,0,0) = some P880L13049S0O0.box := by decide +kernel
theorem sourceP880L13075S0O0 : source (880,13075,0,0) = some P880L13075S0O0.box := by decide +kernel
theorem sourceP880L13174S0O0 : source (880,13174,0,0) = some P880L13174S0O0.box := by decide +kernel
theorem sourceP880L13201S2O0 : source (880,13201,2,0) = some P880L13201S2O0.box := by decide +kernel
theorem sourceP880L13201S3O0 : source (880,13201,3,0) = some P880L13201S3O0.box := by decide +kernel
theorem sourceP880L13250S0O0 : source (880,13250,0,0) = some P880L13250S0O0.box := by decide +kernel
theorem sourceP880L13250S2O0 : source (880,13250,2,0) = some P880L13250S2O0.box := by decide +kernel
theorem sourceP880L13286S0O0 : source (880,13286,0,0) = some P880L13286S0O0.box := by decide +kernel
theorem sourceP880L13286S1O0 : source (880,13286,1,0) = some P880L13286S1O0.box := by decide +kernel
theorem sourceP880L13376S0O0 : source (880,13376,0,0) = some P880L13376S0O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (880,12858,5,0) ∨ k = (880,12960,0,0) ∨ k = (880,12960,1,0) ∨ k = (880,12987,1,0) ∨ k = (880,12987,2,0) ∨ k = (880,13024,0,0) ∨ k = (880,13049,0,0) ∨ k = (880,13075,0,0) ∨ k = (880,13174,0,0) ∨ k = (880,13201,2,0) ∨ k = (880,13201,3,0) ∨ k = (880,13250,0,0) ∨ k = (880,13250,2,0) ∨ k = (880,13286,0,0) ∨ k = (880,13286,1,0) ∨ k = (880,13376,0,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0880.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P880L12858S5O0.box = b := Option.some.inj (sourceP880L12858S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0027.rowP880L12858S5O0 p w inside
  · subst k
    have same : P880L12960S0O0.box = b := Option.some.inj (sourceP880L12960S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0027.rowP880L12960S0O0 p w inside
  · subst k
    have same : P880L12960S1O0.box = b := Option.some.inj (sourceP880L12960S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0027.rowP880L12960S1O0 p w inside
  · subst k
    have same : P880L12987S1O0.box = b := Option.some.inj (sourceP880L12987S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0027.rowP880L12987S1O0 p w inside
  · subst k
    have same : P880L12987S2O0.box = b := Option.some.inj (sourceP880L12987S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0027.rowP880L12987S2O0 p w inside
  · subst k
    have same : P880L13024S0O0.box = b := Option.some.inj (sourceP880L13024S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0027.rowP880L13024S0O0 p w inside
  · subst k
    have same : P880L13049S0O0.box = b := Option.some.inj (sourceP880L13049S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0027.rowP880L13049S0O0 p w inside
  · subst k
    have same : P880L13075S0O0.box = b := Option.some.inj (sourceP880L13075S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0027.rowP880L13075S0O0 p w inside
  · subst k
    have same : P880L13174S0O0.box = b := Option.some.inj (sourceP880L13174S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0027.rowP880L13174S0O0 p w inside
  · subst k
    have same : P880L13201S2O0.box = b := Option.some.inj (sourceP880L13201S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0027.rowP880L13201S2O0 p w inside
  · subst k
    have same : P880L13201S3O0.box = b := Option.some.inj (sourceP880L13201S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0027.rowP880L13201S3O0 p w inside
  · subst k
    have same : P880L13250S0O0.box = b := Option.some.inj (sourceP880L13250S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0027.rowP880L13250S0O0 p w inside
  · subst k
    have same : P880L13250S2O0.box = b := Option.some.inj (sourceP880L13250S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0027.rowP880L13250S2O0 p w inside
  · subst k
    have same : P880L13286S0O0.box = b := Option.some.inj (sourceP880L13286S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0027.rowP880L13286S0O0 p w inside
  · subst k
    have same : P880L13286S1O0.box = b := Option.some.inj (sourceP880L13286S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0027.rowP880L13286S1O0 p w inside
  · subst k
    have same : P880L13376S0O0.box = b := Option.some.inj (sourceP880L13376S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0027.rowP880L13376S0O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0880Block0027
