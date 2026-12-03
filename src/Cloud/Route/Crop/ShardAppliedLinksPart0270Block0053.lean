import Cloud.Route.Crop.AppliedLinksPart0270Block0053
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0270Block0053
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((270,14545,2,0),P270L14545S2O0.box),((270,14580,0,0),P270L14580S0O0.box),((270,14580,1,0),P270L14580S1O0.box),((270,14580,3,0),P270L14580S3O0.box),((270,14580,4,0),P270L14580S4O0.box),((270,14580,5,0),P270L14580S5O0.box),((270,14580,6,0),P270L14580S6O0.box),((270,14580,7,0),P270L14580S7O0.box),((270,14580,8,0),P270L14580S8O0.box),((270,14935,0,0),P270L14935S0O0.box),((270,14935,1,0),P270L14935S1O0.box),((270,15232,1,0),P270L15232S1O0.box),((270,15232,3,0),P270L15232S3O0.box),((270,15598,0,0),P270L15598S0O0.box),((270,15650,1,0),P270L15650S1O0.box),((270,15650,2,0),P270L15650S2O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP270L14545S2O0 : source (270,14545,2,0) = some P270L14545S2O0.box := by decide +kernel
theorem sourceP270L14580S0O0 : source (270,14580,0,0) = some P270L14580S0O0.box := by decide +kernel
theorem sourceP270L14580S1O0 : source (270,14580,1,0) = some P270L14580S1O0.box := by decide +kernel
theorem sourceP270L14580S3O0 : source (270,14580,3,0) = some P270L14580S3O0.box := by decide +kernel
theorem sourceP270L14580S4O0 : source (270,14580,4,0) = some P270L14580S4O0.box := by decide +kernel
theorem sourceP270L14580S5O0 : source (270,14580,5,0) = some P270L14580S5O0.box := by decide +kernel
theorem sourceP270L14580S6O0 : source (270,14580,6,0) = some P270L14580S6O0.box := by decide +kernel
theorem sourceP270L14580S7O0 : source (270,14580,7,0) = some P270L14580S7O0.box := by decide +kernel
theorem sourceP270L14580S8O0 : source (270,14580,8,0) = some P270L14580S8O0.box := by decide +kernel
theorem sourceP270L14935S0O0 : source (270,14935,0,0) = some P270L14935S0O0.box := by decide +kernel
theorem sourceP270L14935S1O0 : source (270,14935,1,0) = some P270L14935S1O0.box := by decide +kernel
theorem sourceP270L15232S1O0 : source (270,15232,1,0) = some P270L15232S1O0.box := by decide +kernel
theorem sourceP270L15232S3O0 : source (270,15232,3,0) = some P270L15232S3O0.box := by decide +kernel
theorem sourceP270L15598S0O0 : source (270,15598,0,0) = some P270L15598S0O0.box := by decide +kernel
theorem sourceP270L15650S1O0 : source (270,15650,1,0) = some P270L15650S1O0.box := by decide +kernel
theorem sourceP270L15650S2O0 : source (270,15650,2,0) = some P270L15650S2O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (270,14545,2,0) ∨ k = (270,14580,0,0) ∨ k = (270,14580,1,0) ∨ k = (270,14580,3,0) ∨ k = (270,14580,4,0) ∨ k = (270,14580,5,0) ∨ k = (270,14580,6,0) ∨ k = (270,14580,7,0) ∨ k = (270,14580,8,0) ∨ k = (270,14935,0,0) ∨ k = (270,14935,1,0) ∨ k = (270,15232,1,0) ∨ k = (270,15232,3,0) ∨ k = (270,15598,0,0) ∨ k = (270,15650,1,0) ∨ k = (270,15650,2,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0270.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P270L14545S2O0.box = b := Option.some.inj (sourceP270L14545S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0053.rowP270L14545S2O0 p w inside
  · subst k
    have same : P270L14580S0O0.box = b := Option.some.inj (sourceP270L14580S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0053.rowP270L14580S0O0 p w inside
  · subst k
    have same : P270L14580S1O0.box = b := Option.some.inj (sourceP270L14580S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0053.rowP270L14580S1O0 p w inside
  · subst k
    have same : P270L14580S3O0.box = b := Option.some.inj (sourceP270L14580S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0053.rowP270L14580S3O0 p w inside
  · subst k
    have same : P270L14580S4O0.box = b := Option.some.inj (sourceP270L14580S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0053.rowP270L14580S4O0 p w inside
  · subst k
    have same : P270L14580S5O0.box = b := Option.some.inj (sourceP270L14580S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0053.rowP270L14580S5O0 p w inside
  · subst k
    have same : P270L14580S6O0.box = b := Option.some.inj (sourceP270L14580S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0053.rowP270L14580S6O0 p w inside
  · subst k
    have same : P270L14580S7O0.box = b := Option.some.inj (sourceP270L14580S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0053.rowP270L14580S7O0 p w inside
  · subst k
    have same : P270L14580S8O0.box = b := Option.some.inj (sourceP270L14580S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0053.rowP270L14580S8O0 p w inside
  · subst k
    have same : P270L14935S0O0.box = b := Option.some.inj (sourceP270L14935S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0053.rowP270L14935S0O0 p w inside
  · subst k
    have same : P270L14935S1O0.box = b := Option.some.inj (sourceP270L14935S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0053.rowP270L14935S1O0 p w inside
  · subst k
    have same : P270L15232S1O0.box = b := Option.some.inj (sourceP270L15232S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0053.rowP270L15232S1O0 p w inside
  · subst k
    have same : P270L15232S3O0.box = b := Option.some.inj (sourceP270L15232S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0053.rowP270L15232S3O0 p w inside
  · subst k
    have same : P270L15598S0O0.box = b := Option.some.inj (sourceP270L15598S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0053.rowP270L15598S0O0 p w inside
  · subst k
    have same : P270L15650S1O0.box = b := Option.some.inj (sourceP270L15650S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0053.rowP270L15650S1O0 p w inside
  · subst k
    have same : P270L15650S2O0.box = b := Option.some.inj (sourceP270L15650S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0053.rowP270L15650S2O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0270Block0053
