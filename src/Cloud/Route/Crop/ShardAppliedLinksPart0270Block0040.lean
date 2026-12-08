import Cloud.Route.Crop.AppliedLinksPart0270Block0040
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0270Block0040
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((270,9116,1,0),P270L9116S1O0.box),((270,9123,0,0),P270L9123S0O0.box),((270,9123,1,0),P270L9123S1O0.box),((270,9129,0,0),P270L9129S0O0.box),((270,9129,1,0),P270L9129S1O0.box),((270,9135,0,0),P270L9135S0O0.box),((270,9135,1,0),P270L9135S1O0.box),((270,9349,0,0),P270L9349S0O0.box),((270,9349,1,0),P270L9349S1O0.box),((270,9349,8,0),P270L9349S8O0.box),((270,9349,12,0),P270L9349S12O0.box),((270,9350,0,0),P270L9350S0O0.box),((270,9350,3,0),P270L9350S3O0.box),((270,9350,10,0),P270L9350S10O0.box),((270,9351,0,0),P270L9351S0O0.box),((270,9351,3,0),P270L9351S3O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP270L9116S1O0 : source (270,9116,1,0) = some P270L9116S1O0.box := by decide +kernel
theorem sourceP270L9123S0O0 : source (270,9123,0,0) = some P270L9123S0O0.box := by decide +kernel
theorem sourceP270L9123S1O0 : source (270,9123,1,0) = some P270L9123S1O0.box := by decide +kernel
theorem sourceP270L9129S0O0 : source (270,9129,0,0) = some P270L9129S0O0.box := by decide +kernel
theorem sourceP270L9129S1O0 : source (270,9129,1,0) = some P270L9129S1O0.box := by decide +kernel
theorem sourceP270L9135S0O0 : source (270,9135,0,0) = some P270L9135S0O0.box := by decide +kernel
theorem sourceP270L9135S1O0 : source (270,9135,1,0) = some P270L9135S1O0.box := by decide +kernel
theorem sourceP270L9349S0O0 : source (270,9349,0,0) = some P270L9349S0O0.box := by decide +kernel
theorem sourceP270L9349S1O0 : source (270,9349,1,0) = some P270L9349S1O0.box := by decide +kernel
theorem sourceP270L9349S8O0 : source (270,9349,8,0) = some P270L9349S8O0.box := by decide +kernel
theorem sourceP270L9349S12O0 : source (270,9349,12,0) = some P270L9349S12O0.box := by decide +kernel
theorem sourceP270L9350S0O0 : source (270,9350,0,0) = some P270L9350S0O0.box := by decide +kernel
theorem sourceP270L9350S3O0 : source (270,9350,3,0) = some P270L9350S3O0.box := by decide +kernel
theorem sourceP270L9350S10O0 : source (270,9350,10,0) = some P270L9350S10O0.box := by decide +kernel
theorem sourceP270L9351S0O0 : source (270,9351,0,0) = some P270L9351S0O0.box := by decide +kernel
theorem sourceP270L9351S3O0 : source (270,9351,3,0) = some P270L9351S3O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (270,9116,1,0) ∨ k = (270,9123,0,0) ∨ k = (270,9123,1,0) ∨ k = (270,9129,0,0) ∨ k = (270,9129,1,0) ∨ k = (270,9135,0,0) ∨ k = (270,9135,1,0) ∨ k = (270,9349,0,0) ∨ k = (270,9349,1,0) ∨ k = (270,9349,8,0) ∨ k = (270,9349,12,0) ∨ k = (270,9350,0,0) ∨ k = (270,9350,3,0) ∨ k = (270,9350,10,0) ∨ k = (270,9351,0,0) ∨ k = (270,9351,3,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0270.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P270L9116S1O0.box = b := Option.some.inj (sourceP270L9116S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0040.rowP270L9116S1O0 p w inside
  · subst k
    have same : P270L9123S0O0.box = b := Option.some.inj (sourceP270L9123S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0040.rowP270L9123S0O0 p w inside
  · subst k
    have same : P270L9123S1O0.box = b := Option.some.inj (sourceP270L9123S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0040.rowP270L9123S1O0 p w inside
  · subst k
    have same : P270L9129S0O0.box = b := Option.some.inj (sourceP270L9129S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0040.rowP270L9129S0O0 p w inside
  · subst k
    have same : P270L9129S1O0.box = b := Option.some.inj (sourceP270L9129S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0040.rowP270L9129S1O0 p w inside
  · subst k
    have same : P270L9135S0O0.box = b := Option.some.inj (sourceP270L9135S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0040.rowP270L9135S0O0 p w inside
  · subst k
    have same : P270L9135S1O0.box = b := Option.some.inj (sourceP270L9135S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0040.rowP270L9135S1O0 p w inside
  · subst k
    have same : P270L9349S0O0.box = b := Option.some.inj (sourceP270L9349S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0040.rowP270L9349S0O0 p w inside
  · subst k
    have same : P270L9349S1O0.box = b := Option.some.inj (sourceP270L9349S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0040.rowP270L9349S1O0 p w inside
  · subst k
    have same : P270L9349S8O0.box = b := Option.some.inj (sourceP270L9349S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0040.rowP270L9349S8O0 p w inside
  · subst k
    have same : P270L9349S12O0.box = b := Option.some.inj (sourceP270L9349S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0040.rowP270L9349S12O0 p w inside
  · subst k
    have same : P270L9350S0O0.box = b := Option.some.inj (sourceP270L9350S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0040.rowP270L9350S0O0 p w inside
  · subst k
    have same : P270L9350S3O0.box = b := Option.some.inj (sourceP270L9350S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0040.rowP270L9350S3O0 p w inside
  · subst k
    have same : P270L9350S10O0.box = b := Option.some.inj (sourceP270L9350S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0040.rowP270L9350S10O0 p w inside
  · subst k
    have same : P270L9351S0O0.box = b := Option.some.inj (sourceP270L9351S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0040.rowP270L9351S0O0 p w inside
  · subst k
    have same : P270L9351S3O0.box = b := Option.some.inj (sourceP270L9351S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0040.rowP270L9351S3O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0270Block0040
