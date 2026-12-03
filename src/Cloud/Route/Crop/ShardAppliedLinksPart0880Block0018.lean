import Cloud.Route.Crop.AppliedLinksPart0880Block0018
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0880Block0018
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((880,12219,8,0),P880L12219S8O0.box),((880,12219,20,0),P880L12219S20O0.box),((880,12232,1,0),P880L12232S1O0.box),((880,12232,2,0),P880L12232S2O0.box),((880,12232,3,0),P880L12232S3O0.box),((880,12232,4,0),P880L12232S4O0.box),((880,12232,5,0),P880L12232S5O0.box),((880,12232,6,0),P880L12232S6O0.box),((880,12232,27,0),P880L12232S27O0.box),((880,12233,2,0),P880L12233S2O0.box),((880,12233,3,0),P880L12233S3O0.box),((880,12251,2,0),P880L12251S2O0.box),((880,12279,1,0),P880L12279S1O0.box),((880,12279,2,0),P880L12279S2O0.box),((880,12279,11,0),P880L12279S11O0.box),((880,12286,0,0),P880L12286S0O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP880L12219S8O0 : source (880,12219,8,0) = some P880L12219S8O0.box := by decide +kernel
theorem sourceP880L12219S20O0 : source (880,12219,20,0) = some P880L12219S20O0.box := by decide +kernel
theorem sourceP880L12232S1O0 : source (880,12232,1,0) = some P880L12232S1O0.box := by decide +kernel
theorem sourceP880L12232S2O0 : source (880,12232,2,0) = some P880L12232S2O0.box := by decide +kernel
theorem sourceP880L12232S3O0 : source (880,12232,3,0) = some P880L12232S3O0.box := by decide +kernel
theorem sourceP880L12232S4O0 : source (880,12232,4,0) = some P880L12232S4O0.box := by decide +kernel
theorem sourceP880L12232S5O0 : source (880,12232,5,0) = some P880L12232S5O0.box := by decide +kernel
theorem sourceP880L12232S6O0 : source (880,12232,6,0) = some P880L12232S6O0.box := by decide +kernel
theorem sourceP880L12232S27O0 : source (880,12232,27,0) = some P880L12232S27O0.box := by decide +kernel
theorem sourceP880L12233S2O0 : source (880,12233,2,0) = some P880L12233S2O0.box := by decide +kernel
theorem sourceP880L12233S3O0 : source (880,12233,3,0) = some P880L12233S3O0.box := by decide +kernel
theorem sourceP880L12251S2O0 : source (880,12251,2,0) = some P880L12251S2O0.box := by decide +kernel
theorem sourceP880L12279S1O0 : source (880,12279,1,0) = some P880L12279S1O0.box := by decide +kernel
theorem sourceP880L12279S2O0 : source (880,12279,2,0) = some P880L12279S2O0.box := by decide +kernel
theorem sourceP880L12279S11O0 : source (880,12279,11,0) = some P880L12279S11O0.box := by decide +kernel
theorem sourceP880L12286S0O0 : source (880,12286,0,0) = some P880L12286S0O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (880,12219,8,0) ∨ k = (880,12219,20,0) ∨ k = (880,12232,1,0) ∨ k = (880,12232,2,0) ∨ k = (880,12232,3,0) ∨ k = (880,12232,4,0) ∨ k = (880,12232,5,0) ∨ k = (880,12232,6,0) ∨ k = (880,12232,27,0) ∨ k = (880,12233,2,0) ∨ k = (880,12233,3,0) ∨ k = (880,12251,2,0) ∨ k = (880,12279,1,0) ∨ k = (880,12279,2,0) ∨ k = (880,12279,11,0) ∨ k = (880,12286,0,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0880.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P880L12219S8O0.box = b := Option.some.inj (sourceP880L12219S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0018.rowP880L12219S8O0 p w inside
  · subst k
    have same : P880L12219S20O0.box = b := Option.some.inj (sourceP880L12219S20O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0018.rowP880L12219S20O0 p w inside
  · subst k
    have same : P880L12232S1O0.box = b := Option.some.inj (sourceP880L12232S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0018.rowP880L12232S1O0 p w inside
  · subst k
    have same : P880L12232S2O0.box = b := Option.some.inj (sourceP880L12232S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0018.rowP880L12232S2O0 p w inside
  · subst k
    have same : P880L12232S3O0.box = b := Option.some.inj (sourceP880L12232S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0018.rowP880L12232S3O0 p w inside
  · subst k
    have same : P880L12232S4O0.box = b := Option.some.inj (sourceP880L12232S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0018.rowP880L12232S4O0 p w inside
  · subst k
    have same : P880L12232S5O0.box = b := Option.some.inj (sourceP880L12232S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0018.rowP880L12232S5O0 p w inside
  · subst k
    have same : P880L12232S6O0.box = b := Option.some.inj (sourceP880L12232S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0018.rowP880L12232S6O0 p w inside
  · subst k
    have same : P880L12232S27O0.box = b := Option.some.inj (sourceP880L12232S27O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0018.rowP880L12232S27O0 p w inside
  · subst k
    have same : P880L12233S2O0.box = b := Option.some.inj (sourceP880L12233S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0018.rowP880L12233S2O0 p w inside
  · subst k
    have same : P880L12233S3O0.box = b := Option.some.inj (sourceP880L12233S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0018.rowP880L12233S3O0 p w inside
  · subst k
    have same : P880L12251S2O0.box = b := Option.some.inj (sourceP880L12251S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0018.rowP880L12251S2O0 p w inside
  · subst k
    have same : P880L12279S1O0.box = b := Option.some.inj (sourceP880L12279S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0018.rowP880L12279S1O0 p w inside
  · subst k
    have same : P880L12279S2O0.box = b := Option.some.inj (sourceP880L12279S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0018.rowP880L12279S2O0 p w inside
  · subst k
    have same : P880L12279S11O0.box = b := Option.some.inj (sourceP880L12279S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0018.rowP880L12279S11O0 p w inside
  · subst k
    have same : P880L12286S0O0.box = b := Option.some.inj (sourceP880L12286S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0018.rowP880L12286S0O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0880Block0018
