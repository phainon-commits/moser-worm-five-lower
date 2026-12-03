import Cloud.Route.Crop.AppliedLinksPart0270Block0042
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0270Block0042
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((270,9378,3,0),P270L9378S3O0.box),((270,9379,0,0),P270L9379S0O0.box),((270,9379,1,0),P270L9379S1O0.box),((270,9383,0,0),P270L9383S0O0.box),((270,9383,1,0),P270L9383S1O0.box),((270,9383,3,0),P270L9383S3O0.box),((270,9384,0,0),P270L9384S0O0.box),((270,9384,1,0),P270L9384S1O0.box),((270,9384,4,0),P270L9384S4O0.box),((270,9397,3,0),P270L9397S3O0.box),((270,9397,4,0),P270L9397S4O0.box),((270,9397,5,0),P270L9397S5O0.box),((270,9497,4,0),P270L9497S4O0.box),((270,9497,5,0),P270L9497S5O0.box),((270,9797,0,0),P270L9797S0O0.box),((270,9797,1,0),P270L9797S1O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP270L9378S3O0 : source (270,9378,3,0) = some P270L9378S3O0.box := by decide +kernel
theorem sourceP270L9379S0O0 : source (270,9379,0,0) = some P270L9379S0O0.box := by decide +kernel
theorem sourceP270L9379S1O0 : source (270,9379,1,0) = some P270L9379S1O0.box := by decide +kernel
theorem sourceP270L9383S0O0 : source (270,9383,0,0) = some P270L9383S0O0.box := by decide +kernel
theorem sourceP270L9383S1O0 : source (270,9383,1,0) = some P270L9383S1O0.box := by decide +kernel
theorem sourceP270L9383S3O0 : source (270,9383,3,0) = some P270L9383S3O0.box := by decide +kernel
theorem sourceP270L9384S0O0 : source (270,9384,0,0) = some P270L9384S0O0.box := by decide +kernel
theorem sourceP270L9384S1O0 : source (270,9384,1,0) = some P270L9384S1O0.box := by decide +kernel
theorem sourceP270L9384S4O0 : source (270,9384,4,0) = some P270L9384S4O0.box := by decide +kernel
theorem sourceP270L9397S3O0 : source (270,9397,3,0) = some P270L9397S3O0.box := by decide +kernel
theorem sourceP270L9397S4O0 : source (270,9397,4,0) = some P270L9397S4O0.box := by decide +kernel
theorem sourceP270L9397S5O0 : source (270,9397,5,0) = some P270L9397S5O0.box := by decide +kernel
theorem sourceP270L9497S4O0 : source (270,9497,4,0) = some P270L9497S4O0.box := by decide +kernel
theorem sourceP270L9497S5O0 : source (270,9497,5,0) = some P270L9497S5O0.box := by decide +kernel
theorem sourceP270L9797S0O0 : source (270,9797,0,0) = some P270L9797S0O0.box := by decide +kernel
theorem sourceP270L9797S1O0 : source (270,9797,1,0) = some P270L9797S1O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (270,9378,3,0) ∨ k = (270,9379,0,0) ∨ k = (270,9379,1,0) ∨ k = (270,9383,0,0) ∨ k = (270,9383,1,0) ∨ k = (270,9383,3,0) ∨ k = (270,9384,0,0) ∨ k = (270,9384,1,0) ∨ k = (270,9384,4,0) ∨ k = (270,9397,3,0) ∨ k = (270,9397,4,0) ∨ k = (270,9397,5,0) ∨ k = (270,9497,4,0) ∨ k = (270,9497,5,0) ∨ k = (270,9797,0,0) ∨ k = (270,9797,1,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0270.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P270L9378S3O0.box = b := Option.some.inj (sourceP270L9378S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0042.rowP270L9378S3O0 p w inside
  · subst k
    have same : P270L9379S0O0.box = b := Option.some.inj (sourceP270L9379S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0042.rowP270L9379S0O0 p w inside
  · subst k
    have same : P270L9379S1O0.box = b := Option.some.inj (sourceP270L9379S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0042.rowP270L9379S1O0 p w inside
  · subst k
    have same : P270L9383S0O0.box = b := Option.some.inj (sourceP270L9383S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0042.rowP270L9383S0O0 p w inside
  · subst k
    have same : P270L9383S1O0.box = b := Option.some.inj (sourceP270L9383S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0042.rowP270L9383S1O0 p w inside
  · subst k
    have same : P270L9383S3O0.box = b := Option.some.inj (sourceP270L9383S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0042.rowP270L9383S3O0 p w inside
  · subst k
    have same : P270L9384S0O0.box = b := Option.some.inj (sourceP270L9384S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0042.rowP270L9384S0O0 p w inside
  · subst k
    have same : P270L9384S1O0.box = b := Option.some.inj (sourceP270L9384S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0042.rowP270L9384S1O0 p w inside
  · subst k
    have same : P270L9384S4O0.box = b := Option.some.inj (sourceP270L9384S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0042.rowP270L9384S4O0 p w inside
  · subst k
    have same : P270L9397S3O0.box = b := Option.some.inj (sourceP270L9397S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0042.rowP270L9397S3O0 p w inside
  · subst k
    have same : P270L9397S4O0.box = b := Option.some.inj (sourceP270L9397S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0042.rowP270L9397S4O0 p w inside
  · subst k
    have same : P270L9397S5O0.box = b := Option.some.inj (sourceP270L9397S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0042.rowP270L9397S5O0 p w inside
  · subst k
    have same : P270L9497S4O0.box = b := Option.some.inj (sourceP270L9497S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0042.rowP270L9497S4O0 p w inside
  · subst k
    have same : P270L9497S5O0.box = b := Option.some.inj (sourceP270L9497S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0042.rowP270L9497S5O0 p w inside
  · subst k
    have same : P270L9797S0O0.box = b := Option.some.inj (sourceP270L9797S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0042.rowP270L9797S0O0 p w inside
  · subst k
    have same : P270L9797S1O0.box = b := Option.some.inj (sourceP270L9797S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0042.rowP270L9797S1O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0270Block0042
