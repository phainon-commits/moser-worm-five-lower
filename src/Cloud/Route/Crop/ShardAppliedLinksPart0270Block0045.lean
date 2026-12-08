import Cloud.Route.Crop.AppliedLinksPart0270Block0045
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0270Block0045
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((270,9911,2,0),P270L9911S2O0.box),((270,9911,3,0),P270L9911S3O0.box),((270,9916,0,0),P270L9916S0O0.box),((270,9916,2,0),P270L9916S2O0.box),((270,9924,1,0),P270L9924S1O0.box),((270,9926,0,0),P270L9926S0O0.box),((270,9926,2,0),P270L9926S2O0.box),((270,9926,3,0),P270L9926S3O0.box),((270,9926,4,0),P270L9926S4O0.box),((270,9926,5,0),P270L9926S5O0.box),((270,9978,1,0),P270L9978S1O0.box),((270,9987,1,0),P270L9987S1O0.box),((270,9987,4,0),P270L9987S4O0.box),((270,9987,6,0),P270L9987S6O0.box),((270,9987,10,0),P270L9987S10O0.box),((270,9989,4,0),P270L9989S4O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP270L9911S2O0 : source (270,9911,2,0) = some P270L9911S2O0.box := by decide +kernel
theorem sourceP270L9911S3O0 : source (270,9911,3,0) = some P270L9911S3O0.box := by decide +kernel
theorem sourceP270L9916S0O0 : source (270,9916,0,0) = some P270L9916S0O0.box := by decide +kernel
theorem sourceP270L9916S2O0 : source (270,9916,2,0) = some P270L9916S2O0.box := by decide +kernel
theorem sourceP270L9924S1O0 : source (270,9924,1,0) = some P270L9924S1O0.box := by decide +kernel
theorem sourceP270L9926S0O0 : source (270,9926,0,0) = some P270L9926S0O0.box := by decide +kernel
theorem sourceP270L9926S2O0 : source (270,9926,2,0) = some P270L9926S2O0.box := by decide +kernel
theorem sourceP270L9926S3O0 : source (270,9926,3,0) = some P270L9926S3O0.box := by decide +kernel
theorem sourceP270L9926S4O0 : source (270,9926,4,0) = some P270L9926S4O0.box := by decide +kernel
theorem sourceP270L9926S5O0 : source (270,9926,5,0) = some P270L9926S5O0.box := by decide +kernel
theorem sourceP270L9978S1O0 : source (270,9978,1,0) = some P270L9978S1O0.box := by decide +kernel
theorem sourceP270L9987S1O0 : source (270,9987,1,0) = some P270L9987S1O0.box := by decide +kernel
theorem sourceP270L9987S4O0 : source (270,9987,4,0) = some P270L9987S4O0.box := by decide +kernel
theorem sourceP270L9987S6O0 : source (270,9987,6,0) = some P270L9987S6O0.box := by decide +kernel
theorem sourceP270L9987S10O0 : source (270,9987,10,0) = some P270L9987S10O0.box := by decide +kernel
theorem sourceP270L9989S4O0 : source (270,9989,4,0) = some P270L9989S4O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (270,9911,2,0) ∨ k = (270,9911,3,0) ∨ k = (270,9916,0,0) ∨ k = (270,9916,2,0) ∨ k = (270,9924,1,0) ∨ k = (270,9926,0,0) ∨ k = (270,9926,2,0) ∨ k = (270,9926,3,0) ∨ k = (270,9926,4,0) ∨ k = (270,9926,5,0) ∨ k = (270,9978,1,0) ∨ k = (270,9987,1,0) ∨ k = (270,9987,4,0) ∨ k = (270,9987,6,0) ∨ k = (270,9987,10,0) ∨ k = (270,9989,4,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0270.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P270L9911S2O0.box = b := Option.some.inj (sourceP270L9911S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0045.rowP270L9911S2O0 p w inside
  · subst k
    have same : P270L9911S3O0.box = b := Option.some.inj (sourceP270L9911S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0045.rowP270L9911S3O0 p w inside
  · subst k
    have same : P270L9916S0O0.box = b := Option.some.inj (sourceP270L9916S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0045.rowP270L9916S0O0 p w inside
  · subst k
    have same : P270L9916S2O0.box = b := Option.some.inj (sourceP270L9916S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0045.rowP270L9916S2O0 p w inside
  · subst k
    have same : P270L9924S1O0.box = b := Option.some.inj (sourceP270L9924S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0045.rowP270L9924S1O0 p w inside
  · subst k
    have same : P270L9926S0O0.box = b := Option.some.inj (sourceP270L9926S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0045.rowP270L9926S0O0 p w inside
  · subst k
    have same : P270L9926S2O0.box = b := Option.some.inj (sourceP270L9926S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0045.rowP270L9926S2O0 p w inside
  · subst k
    have same : P270L9926S3O0.box = b := Option.some.inj (sourceP270L9926S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0045.rowP270L9926S3O0 p w inside
  · subst k
    have same : P270L9926S4O0.box = b := Option.some.inj (sourceP270L9926S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0045.rowP270L9926S4O0 p w inside
  · subst k
    have same : P270L9926S5O0.box = b := Option.some.inj (sourceP270L9926S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0045.rowP270L9926S5O0 p w inside
  · subst k
    have same : P270L9978S1O0.box = b := Option.some.inj (sourceP270L9978S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0045.rowP270L9978S1O0 p w inside
  · subst k
    have same : P270L9987S1O0.box = b := Option.some.inj (sourceP270L9987S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0045.rowP270L9987S1O0 p w inside
  · subst k
    have same : P270L9987S4O0.box = b := Option.some.inj (sourceP270L9987S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0045.rowP270L9987S4O0 p w inside
  · subst k
    have same : P270L9987S6O0.box = b := Option.some.inj (sourceP270L9987S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0045.rowP270L9987S6O0 p w inside
  · subst k
    have same : P270L9987S10O0.box = b := Option.some.inj (sourceP270L9987S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0045.rowP270L9987S10O0 p w inside
  · subst k
    have same : P270L9989S4O0.box = b := Option.some.inj (sourceP270L9989S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0045.rowP270L9989S4O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0270Block0045
