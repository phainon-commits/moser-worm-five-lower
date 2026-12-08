import Cloud.Route.Crop.AppliedLinksPart0643Block0014
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0643Block0014
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((643,4506,0,0),P643L4506S0O0.box),((643,4506,1,0),P643L4506S1O0.box),((643,4506,2,0),P643L4506S2O0.box),((643,4506,3,0),P643L4506S3O0.box),((643,4506,4,0),P643L4506S4O0.box),((643,4506,5,0),P643L4506S5O0.box),((643,4538,0,0),P643L4538S0O0.box),((643,4573,0,0),P643L4573S0O0.box),((643,4573,1,0),P643L4573S1O0.box),((643,4683,1,0),P643L4683S1O0.box),((643,4699,0,0),P643L4699S0O0.box),((643,4699,1,0),P643L4699S1O0.box),((643,4829,6,0),P643L4829S6O0.box),((643,4863,0,0),P643L4863S0O0.box),((643,4863,1,0),P643L4863S1O0.box),((643,5006,0,0),P643L5006S0O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP643L4506S0O0 : source (643,4506,0,0) = some P643L4506S0O0.box := by decide +kernel
theorem sourceP643L4506S1O0 : source (643,4506,1,0) = some P643L4506S1O0.box := by decide +kernel
theorem sourceP643L4506S2O0 : source (643,4506,2,0) = some P643L4506S2O0.box := by decide +kernel
theorem sourceP643L4506S3O0 : source (643,4506,3,0) = some P643L4506S3O0.box := by decide +kernel
theorem sourceP643L4506S4O0 : source (643,4506,4,0) = some P643L4506S4O0.box := by decide +kernel
theorem sourceP643L4506S5O0 : source (643,4506,5,0) = some P643L4506S5O0.box := by decide +kernel
theorem sourceP643L4538S0O0 : source (643,4538,0,0) = some P643L4538S0O0.box := by decide +kernel
theorem sourceP643L4573S0O0 : source (643,4573,0,0) = some P643L4573S0O0.box := by decide +kernel
theorem sourceP643L4573S1O0 : source (643,4573,1,0) = some P643L4573S1O0.box := by decide +kernel
theorem sourceP643L4683S1O0 : source (643,4683,1,0) = some P643L4683S1O0.box := by decide +kernel
theorem sourceP643L4699S0O0 : source (643,4699,0,0) = some P643L4699S0O0.box := by decide +kernel
theorem sourceP643L4699S1O0 : source (643,4699,1,0) = some P643L4699S1O0.box := by decide +kernel
theorem sourceP643L4829S6O0 : source (643,4829,6,0) = some P643L4829S6O0.box := by decide +kernel
theorem sourceP643L4863S0O0 : source (643,4863,0,0) = some P643L4863S0O0.box := by decide +kernel
theorem sourceP643L4863S1O0 : source (643,4863,1,0) = some P643L4863S1O0.box := by decide +kernel
theorem sourceP643L5006S0O0 : source (643,5006,0,0) = some P643L5006S0O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (643,4506,0,0) ∨ k = (643,4506,1,0) ∨ k = (643,4506,2,0) ∨ k = (643,4506,3,0) ∨ k = (643,4506,4,0) ∨ k = (643,4506,5,0) ∨ k = (643,4538,0,0) ∨ k = (643,4573,0,0) ∨ k = (643,4573,1,0) ∨ k = (643,4683,1,0) ∨ k = (643,4699,0,0) ∨ k = (643,4699,1,0) ∨ k = (643,4829,6,0) ∨ k = (643,4863,0,0) ∨ k = (643,4863,1,0) ∨ k = (643,5006,0,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0643.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P643L4506S0O0.box = b := Option.some.inj (sourceP643L4506S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0014.rowP643L4506S0O0 p w inside
  · subst k
    have same : P643L4506S1O0.box = b := Option.some.inj (sourceP643L4506S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0014.rowP643L4506S1O0 p w inside
  · subst k
    have same : P643L4506S2O0.box = b := Option.some.inj (sourceP643L4506S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0014.rowP643L4506S2O0 p w inside
  · subst k
    have same : P643L4506S3O0.box = b := Option.some.inj (sourceP643L4506S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0014.rowP643L4506S3O0 p w inside
  · subst k
    have same : P643L4506S4O0.box = b := Option.some.inj (sourceP643L4506S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0014.rowP643L4506S4O0 p w inside
  · subst k
    have same : P643L4506S5O0.box = b := Option.some.inj (sourceP643L4506S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0014.rowP643L4506S5O0 p w inside
  · subst k
    have same : P643L4538S0O0.box = b := Option.some.inj (sourceP643L4538S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0014.rowP643L4538S0O0 p w inside
  · subst k
    have same : P643L4573S0O0.box = b := Option.some.inj (sourceP643L4573S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0014.rowP643L4573S0O0 p w inside
  · subst k
    have same : P643L4573S1O0.box = b := Option.some.inj (sourceP643L4573S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0014.rowP643L4573S1O0 p w inside
  · subst k
    have same : P643L4683S1O0.box = b := Option.some.inj (sourceP643L4683S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0014.rowP643L4683S1O0 p w inside
  · subst k
    have same : P643L4699S0O0.box = b := Option.some.inj (sourceP643L4699S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0014.rowP643L4699S0O0 p w inside
  · subst k
    have same : P643L4699S1O0.box = b := Option.some.inj (sourceP643L4699S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0014.rowP643L4699S1O0 p w inside
  · subst k
    have same : P643L4829S6O0.box = b := Option.some.inj (sourceP643L4829S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0014.rowP643L4829S6O0 p w inside
  · subst k
    have same : P643L4863S0O0.box = b := Option.some.inj (sourceP643L4863S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0014.rowP643L4863S0O0 p w inside
  · subst k
    have same : P643L4863S1O0.box = b := Option.some.inj (sourceP643L4863S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0014.rowP643L4863S1O0 p w inside
  · subst k
    have same : P643L5006S0O0.box = b := Option.some.inj (sourceP643L5006S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0014.rowP643L5006S0O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0643Block0014
