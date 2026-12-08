import Cloud.Route.Crop.AppliedLinksPart0643Block0011
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0643Block0011
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((643,4131,0,0),P643L4131S0O0.box),((643,4138,2,0),P643L4138S2O0.box),((643,4138,3,0),P643L4138S3O0.box),((643,4138,8,0),P643L4138S8O0.box),((643,4140,0,0),P643L4140S0O0.box),((643,4140,2,0),P643L4140S2O0.box),((643,4140,3,0),P643L4140S3O0.box),((643,4140,4,0),P643L4140S4O0.box),((643,4146,0,0),P643L4146S0O0.box),((643,4146,1,0),P643L4146S1O0.box),((643,4146,3,0),P643L4146S3O0.box),((643,4146,4,0),P643L4146S4O0.box),((643,4146,5,0),P643L4146S5O0.box),((643,4163,0,0),P643L4163S0O0.box),((643,4170,0,0),P643L4170S0O0.box),((643,4170,1,0),P643L4170S1O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP643L4131S0O0 : source (643,4131,0,0) = some P643L4131S0O0.box := by decide +kernel
theorem sourceP643L4138S2O0 : source (643,4138,2,0) = some P643L4138S2O0.box := by decide +kernel
theorem sourceP643L4138S3O0 : source (643,4138,3,0) = some P643L4138S3O0.box := by decide +kernel
theorem sourceP643L4138S8O0 : source (643,4138,8,0) = some P643L4138S8O0.box := by decide +kernel
theorem sourceP643L4140S0O0 : source (643,4140,0,0) = some P643L4140S0O0.box := by decide +kernel
theorem sourceP643L4140S2O0 : source (643,4140,2,0) = some P643L4140S2O0.box := by decide +kernel
theorem sourceP643L4140S3O0 : source (643,4140,3,0) = some P643L4140S3O0.box := by decide +kernel
theorem sourceP643L4140S4O0 : source (643,4140,4,0) = some P643L4140S4O0.box := by decide +kernel
theorem sourceP643L4146S0O0 : source (643,4146,0,0) = some P643L4146S0O0.box := by decide +kernel
theorem sourceP643L4146S1O0 : source (643,4146,1,0) = some P643L4146S1O0.box := by decide +kernel
theorem sourceP643L4146S3O0 : source (643,4146,3,0) = some P643L4146S3O0.box := by decide +kernel
theorem sourceP643L4146S4O0 : source (643,4146,4,0) = some P643L4146S4O0.box := by decide +kernel
theorem sourceP643L4146S5O0 : source (643,4146,5,0) = some P643L4146S5O0.box := by decide +kernel
theorem sourceP643L4163S0O0 : source (643,4163,0,0) = some P643L4163S0O0.box := by decide +kernel
theorem sourceP643L4170S0O0 : source (643,4170,0,0) = some P643L4170S0O0.box := by decide +kernel
theorem sourceP643L4170S1O0 : source (643,4170,1,0) = some P643L4170S1O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (643,4131,0,0) ∨ k = (643,4138,2,0) ∨ k = (643,4138,3,0) ∨ k = (643,4138,8,0) ∨ k = (643,4140,0,0) ∨ k = (643,4140,2,0) ∨ k = (643,4140,3,0) ∨ k = (643,4140,4,0) ∨ k = (643,4146,0,0) ∨ k = (643,4146,1,0) ∨ k = (643,4146,3,0) ∨ k = (643,4146,4,0) ∨ k = (643,4146,5,0) ∨ k = (643,4163,0,0) ∨ k = (643,4170,0,0) ∨ k = (643,4170,1,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0643.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P643L4131S0O0.box = b := Option.some.inj (sourceP643L4131S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0011.rowP643L4131S0O0 p w inside
  · subst k
    have same : P643L4138S2O0.box = b := Option.some.inj (sourceP643L4138S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0011.rowP643L4138S2O0 p w inside
  · subst k
    have same : P643L4138S3O0.box = b := Option.some.inj (sourceP643L4138S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0011.rowP643L4138S3O0 p w inside
  · subst k
    have same : P643L4138S8O0.box = b := Option.some.inj (sourceP643L4138S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0011.rowP643L4138S8O0 p w inside
  · subst k
    have same : P643L4140S0O0.box = b := Option.some.inj (sourceP643L4140S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0011.rowP643L4140S0O0 p w inside
  · subst k
    have same : P643L4140S2O0.box = b := Option.some.inj (sourceP643L4140S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0011.rowP643L4140S2O0 p w inside
  · subst k
    have same : P643L4140S3O0.box = b := Option.some.inj (sourceP643L4140S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0011.rowP643L4140S3O0 p w inside
  · subst k
    have same : P643L4140S4O0.box = b := Option.some.inj (sourceP643L4140S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0011.rowP643L4140S4O0 p w inside
  · subst k
    have same : P643L4146S0O0.box = b := Option.some.inj (sourceP643L4146S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0011.rowP643L4146S0O0 p w inside
  · subst k
    have same : P643L4146S1O0.box = b := Option.some.inj (sourceP643L4146S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0011.rowP643L4146S1O0 p w inside
  · subst k
    have same : P643L4146S3O0.box = b := Option.some.inj (sourceP643L4146S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0011.rowP643L4146S3O0 p w inside
  · subst k
    have same : P643L4146S4O0.box = b := Option.some.inj (sourceP643L4146S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0011.rowP643L4146S4O0 p w inside
  · subst k
    have same : P643L4146S5O0.box = b := Option.some.inj (sourceP643L4146S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0011.rowP643L4146S5O0 p w inside
  · subst k
    have same : P643L4163S0O0.box = b := Option.some.inj (sourceP643L4163S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0011.rowP643L4163S0O0 p w inside
  · subst k
    have same : P643L4170S0O0.box = b := Option.some.inj (sourceP643L4170S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0011.rowP643L4170S0O0 p w inside
  · subst k
    have same : P643L4170S1O0.box = b := Option.some.inj (sourceP643L4170S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0011.rowP643L4170S1O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0643Block0011
