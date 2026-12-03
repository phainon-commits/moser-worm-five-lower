import Cloud.Route.Crop.AppliedLinksPart0643Block0013
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0643Block0013
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((643,4414,1,0),P643L4414S1O0.box),((643,4414,2,0),P643L4414S2O0.box),((643,4432,1,0),P643L4432S1O0.box),((643,4432,2,0),P643L4432S2O0.box),((643,4432,3,0),P643L4432S3O0.box),((643,4432,4,0),P643L4432S4O0.box),((643,4439,1,0),P643L4439S1O0.box),((643,4439,2,0),P643L4439S2O0.box),((643,4439,3,0),P643L4439S3O0.box),((643,4445,0,0),P643L4445S0O0.box),((643,4445,1,0),P643L4445S1O0.box),((643,4445,2,0),P643L4445S2O0.box),((643,4445,3,0),P643L4445S3O0.box),((643,4445,4,0),P643L4445S4O0.box),((643,4475,0,0),P643L4475S0O0.box),((643,4475,1,0),P643L4475S1O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP643L4414S1O0 : source (643,4414,1,0) = some P643L4414S1O0.box := by decide +kernel
theorem sourceP643L4414S2O0 : source (643,4414,2,0) = some P643L4414S2O0.box := by decide +kernel
theorem sourceP643L4432S1O0 : source (643,4432,1,0) = some P643L4432S1O0.box := by decide +kernel
theorem sourceP643L4432S2O0 : source (643,4432,2,0) = some P643L4432S2O0.box := by decide +kernel
theorem sourceP643L4432S3O0 : source (643,4432,3,0) = some P643L4432S3O0.box := by decide +kernel
theorem sourceP643L4432S4O0 : source (643,4432,4,0) = some P643L4432S4O0.box := by decide +kernel
theorem sourceP643L4439S1O0 : source (643,4439,1,0) = some P643L4439S1O0.box := by decide +kernel
theorem sourceP643L4439S2O0 : source (643,4439,2,0) = some P643L4439S2O0.box := by decide +kernel
theorem sourceP643L4439S3O0 : source (643,4439,3,0) = some P643L4439S3O0.box := by decide +kernel
theorem sourceP643L4445S0O0 : source (643,4445,0,0) = some P643L4445S0O0.box := by decide +kernel
theorem sourceP643L4445S1O0 : source (643,4445,1,0) = some P643L4445S1O0.box := by decide +kernel
theorem sourceP643L4445S2O0 : source (643,4445,2,0) = some P643L4445S2O0.box := by decide +kernel
theorem sourceP643L4445S3O0 : source (643,4445,3,0) = some P643L4445S3O0.box := by decide +kernel
theorem sourceP643L4445S4O0 : source (643,4445,4,0) = some P643L4445S4O0.box := by decide +kernel
theorem sourceP643L4475S0O0 : source (643,4475,0,0) = some P643L4475S0O0.box := by decide +kernel
theorem sourceP643L4475S1O0 : source (643,4475,1,0) = some P643L4475S1O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (643,4414,1,0) ∨ k = (643,4414,2,0) ∨ k = (643,4432,1,0) ∨ k = (643,4432,2,0) ∨ k = (643,4432,3,0) ∨ k = (643,4432,4,0) ∨ k = (643,4439,1,0) ∨ k = (643,4439,2,0) ∨ k = (643,4439,3,0) ∨ k = (643,4445,0,0) ∨ k = (643,4445,1,0) ∨ k = (643,4445,2,0) ∨ k = (643,4445,3,0) ∨ k = (643,4445,4,0) ∨ k = (643,4475,0,0) ∨ k = (643,4475,1,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0643.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P643L4414S1O0.box = b := Option.some.inj (sourceP643L4414S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0013.rowP643L4414S1O0 p w inside
  · subst k
    have same : P643L4414S2O0.box = b := Option.some.inj (sourceP643L4414S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0013.rowP643L4414S2O0 p w inside
  · subst k
    have same : P643L4432S1O0.box = b := Option.some.inj (sourceP643L4432S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0013.rowP643L4432S1O0 p w inside
  · subst k
    have same : P643L4432S2O0.box = b := Option.some.inj (sourceP643L4432S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0013.rowP643L4432S2O0 p w inside
  · subst k
    have same : P643L4432S3O0.box = b := Option.some.inj (sourceP643L4432S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0013.rowP643L4432S3O0 p w inside
  · subst k
    have same : P643L4432S4O0.box = b := Option.some.inj (sourceP643L4432S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0013.rowP643L4432S4O0 p w inside
  · subst k
    have same : P643L4439S1O0.box = b := Option.some.inj (sourceP643L4439S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0013.rowP643L4439S1O0 p w inside
  · subst k
    have same : P643L4439S2O0.box = b := Option.some.inj (sourceP643L4439S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0013.rowP643L4439S2O0 p w inside
  · subst k
    have same : P643L4439S3O0.box = b := Option.some.inj (sourceP643L4439S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0013.rowP643L4439S3O0 p w inside
  · subst k
    have same : P643L4445S0O0.box = b := Option.some.inj (sourceP643L4445S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0013.rowP643L4445S0O0 p w inside
  · subst k
    have same : P643L4445S1O0.box = b := Option.some.inj (sourceP643L4445S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0013.rowP643L4445S1O0 p w inside
  · subst k
    have same : P643L4445S2O0.box = b := Option.some.inj (sourceP643L4445S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0013.rowP643L4445S2O0 p w inside
  · subst k
    have same : P643L4445S3O0.box = b := Option.some.inj (sourceP643L4445S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0013.rowP643L4445S3O0 p w inside
  · subst k
    have same : P643L4445S4O0.box = b := Option.some.inj (sourceP643L4445S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0013.rowP643L4445S4O0 p w inside
  · subst k
    have same : P643L4475S0O0.box = b := Option.some.inj (sourceP643L4475S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0013.rowP643L4475S0O0 p w inside
  · subst k
    have same : P643L4475S1O0.box = b := Option.some.inj (sourceP643L4475S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0013.rowP643L4475S1O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0643Block0013
