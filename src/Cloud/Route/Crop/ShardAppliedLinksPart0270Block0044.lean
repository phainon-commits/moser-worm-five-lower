import Cloud.Route.Crop.AppliedLinksPart0270Block0044
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0270Block0044
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((270,9878,1,0),P270L9878S1O0.box),((270,9878,2,0),P270L9878S2O0.box),((270,9886,0,0),P270L9886S0O0.box),((270,9892,3,0),P270L9892S3O0.box),((270,9900,0,0),P270L9900S0O0.box),((270,9900,1,0),P270L9900S1O0.box),((270,9900,2,0),P270L9900S2O0.box),((270,9900,3,0),P270L9900S3O0.box),((270,9905,0,0),P270L9905S0O0.box),((270,9909,0,0),P270L9909S0O0.box),((270,9909,1,0),P270L9909S1O0.box),((270,9909,2,0),P270L9909S2O0.box),((270,9909,3,0),P270L9909S3O0.box),((270,9909,4,0),P270L9909S4O0.box),((270,9911,0,0),P270L9911S0O0.box),((270,9911,1,0),P270L9911S1O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP270L9878S1O0 : source (270,9878,1,0) = some P270L9878S1O0.box := by decide +kernel
theorem sourceP270L9878S2O0 : source (270,9878,2,0) = some P270L9878S2O0.box := by decide +kernel
theorem sourceP270L9886S0O0 : source (270,9886,0,0) = some P270L9886S0O0.box := by decide +kernel
theorem sourceP270L9892S3O0 : source (270,9892,3,0) = some P270L9892S3O0.box := by decide +kernel
theorem sourceP270L9900S0O0 : source (270,9900,0,0) = some P270L9900S0O0.box := by decide +kernel
theorem sourceP270L9900S1O0 : source (270,9900,1,0) = some P270L9900S1O0.box := by decide +kernel
theorem sourceP270L9900S2O0 : source (270,9900,2,0) = some P270L9900S2O0.box := by decide +kernel
theorem sourceP270L9900S3O0 : source (270,9900,3,0) = some P270L9900S3O0.box := by decide +kernel
theorem sourceP270L9905S0O0 : source (270,9905,0,0) = some P270L9905S0O0.box := by decide +kernel
theorem sourceP270L9909S0O0 : source (270,9909,0,0) = some P270L9909S0O0.box := by decide +kernel
theorem sourceP270L9909S1O0 : source (270,9909,1,0) = some P270L9909S1O0.box := by decide +kernel
theorem sourceP270L9909S2O0 : source (270,9909,2,0) = some P270L9909S2O0.box := by decide +kernel
theorem sourceP270L9909S3O0 : source (270,9909,3,0) = some P270L9909S3O0.box := by decide +kernel
theorem sourceP270L9909S4O0 : source (270,9909,4,0) = some P270L9909S4O0.box := by decide +kernel
theorem sourceP270L9911S0O0 : source (270,9911,0,0) = some P270L9911S0O0.box := by decide +kernel
theorem sourceP270L9911S1O0 : source (270,9911,1,0) = some P270L9911S1O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (270,9878,1,0) ∨ k = (270,9878,2,0) ∨ k = (270,9886,0,0) ∨ k = (270,9892,3,0) ∨ k = (270,9900,0,0) ∨ k = (270,9900,1,0) ∨ k = (270,9900,2,0) ∨ k = (270,9900,3,0) ∨ k = (270,9905,0,0) ∨ k = (270,9909,0,0) ∨ k = (270,9909,1,0) ∨ k = (270,9909,2,0) ∨ k = (270,9909,3,0) ∨ k = (270,9909,4,0) ∨ k = (270,9911,0,0) ∨ k = (270,9911,1,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0270.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P270L9878S1O0.box = b := Option.some.inj (sourceP270L9878S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0044.rowP270L9878S1O0 p w inside
  · subst k
    have same : P270L9878S2O0.box = b := Option.some.inj (sourceP270L9878S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0044.rowP270L9878S2O0 p w inside
  · subst k
    have same : P270L9886S0O0.box = b := Option.some.inj (sourceP270L9886S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0044.rowP270L9886S0O0 p w inside
  · subst k
    have same : P270L9892S3O0.box = b := Option.some.inj (sourceP270L9892S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0044.rowP270L9892S3O0 p w inside
  · subst k
    have same : P270L9900S0O0.box = b := Option.some.inj (sourceP270L9900S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0044.rowP270L9900S0O0 p w inside
  · subst k
    have same : P270L9900S1O0.box = b := Option.some.inj (sourceP270L9900S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0044.rowP270L9900S1O0 p w inside
  · subst k
    have same : P270L9900S2O0.box = b := Option.some.inj (sourceP270L9900S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0044.rowP270L9900S2O0 p w inside
  · subst k
    have same : P270L9900S3O0.box = b := Option.some.inj (sourceP270L9900S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0044.rowP270L9900S3O0 p w inside
  · subst k
    have same : P270L9905S0O0.box = b := Option.some.inj (sourceP270L9905S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0044.rowP270L9905S0O0 p w inside
  · subst k
    have same : P270L9909S0O0.box = b := Option.some.inj (sourceP270L9909S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0044.rowP270L9909S0O0 p w inside
  · subst k
    have same : P270L9909S1O0.box = b := Option.some.inj (sourceP270L9909S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0044.rowP270L9909S1O0 p w inside
  · subst k
    have same : P270L9909S2O0.box = b := Option.some.inj (sourceP270L9909S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0044.rowP270L9909S2O0 p w inside
  · subst k
    have same : P270L9909S3O0.box = b := Option.some.inj (sourceP270L9909S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0044.rowP270L9909S3O0 p w inside
  · subst k
    have same : P270L9909S4O0.box = b := Option.some.inj (sourceP270L9909S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0044.rowP270L9909S4O0 p w inside
  · subst k
    have same : P270L9911S0O0.box = b := Option.some.inj (sourceP270L9911S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0044.rowP270L9911S0O0 p w inside
  · subst k
    have same : P270L9911S1O0.box = b := Option.some.inj (sourceP270L9911S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0044.rowP270L9911S1O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0270Block0044
