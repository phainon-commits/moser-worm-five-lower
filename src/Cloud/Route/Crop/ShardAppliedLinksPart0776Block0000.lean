import Cloud.Route.Crop.AppliedLinksPart0776Block0000
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0776Block0000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((776,132,0,0),P776L132S0O0.box),((776,132,1,0),P776L132S1O0.box),((776,132,2,0),P776L132S2O0.box),((776,132,3,0),P776L132S3O0.box),((776,132,4,0),P776L132S4O0.box),((776,179,0,0),P776L179S0O0.box),((776,179,1,0),P776L179S1O0.box),((776,179,2,0),P776L179S2O0.box),((776,179,3,0),P776L179S3O0.box),((776,179,4,0),P776L179S4O0.box),((776,179,5,0),P776L179S5O0.box),((776,192,0,0),P776L192S0O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP776L132S0O0 : source (776,132,0,0) = some P776L132S0O0.box := by decide +kernel
theorem sourceP776L132S1O0 : source (776,132,1,0) = some P776L132S1O0.box := by decide +kernel
theorem sourceP776L132S2O0 : source (776,132,2,0) = some P776L132S2O0.box := by decide +kernel
theorem sourceP776L132S3O0 : source (776,132,3,0) = some P776L132S3O0.box := by decide +kernel
theorem sourceP776L132S4O0 : source (776,132,4,0) = some P776L132S4O0.box := by decide +kernel
theorem sourceP776L179S0O0 : source (776,179,0,0) = some P776L179S0O0.box := by decide +kernel
theorem sourceP776L179S1O0 : source (776,179,1,0) = some P776L179S1O0.box := by decide +kernel
theorem sourceP776L179S2O0 : source (776,179,2,0) = some P776L179S2O0.box := by decide +kernel
theorem sourceP776L179S3O0 : source (776,179,3,0) = some P776L179S3O0.box := by decide +kernel
theorem sourceP776L179S4O0 : source (776,179,4,0) = some P776L179S4O0.box := by decide +kernel
theorem sourceP776L179S5O0 : source (776,179,5,0) = some P776L179S5O0.box := by decide +kernel
theorem sourceP776L192S0O0 : source (776,192,0,0) = some P776L192S0O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (776,132,0,0) ∨ k = (776,132,1,0) ∨ k = (776,132,2,0) ∨ k = (776,132,3,0) ∨ k = (776,132,4,0) ∨ k = (776,179,0,0) ∨ k = (776,179,1,0) ∨ k = (776,179,2,0) ∨ k = (776,179,3,0) ∨ k = (776,179,4,0) ∨ k = (776,179,5,0) ∨ k = (776,192,0,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0776.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11
  · subst k
    have same : P776L132S0O0.box = b := Option.some.inj (sourceP776L132S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0776Block0000.rowP776L132S0O0 p w inside
  · subst k
    have same : P776L132S1O0.box = b := Option.some.inj (sourceP776L132S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0776Block0000.rowP776L132S1O0 p w inside
  · subst k
    have same : P776L132S2O0.box = b := Option.some.inj (sourceP776L132S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0776Block0000.rowP776L132S2O0 p w inside
  · subst k
    have same : P776L132S3O0.box = b := Option.some.inj (sourceP776L132S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0776Block0000.rowP776L132S3O0 p w inside
  · subst k
    have same : P776L132S4O0.box = b := Option.some.inj (sourceP776L132S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0776Block0000.rowP776L132S4O0 p w inside
  · subst k
    have same : P776L179S0O0.box = b := Option.some.inj (sourceP776L179S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0776Block0000.rowP776L179S0O0 p w inside
  · subst k
    have same : P776L179S1O0.box = b := Option.some.inj (sourceP776L179S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0776Block0000.rowP776L179S1O0 p w inside
  · subst k
    have same : P776L179S2O0.box = b := Option.some.inj (sourceP776L179S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0776Block0000.rowP776L179S2O0 p w inside
  · subst k
    have same : P776L179S3O0.box = b := Option.some.inj (sourceP776L179S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0776Block0000.rowP776L179S3O0 p w inside
  · subst k
    have same : P776L179S4O0.box = b := Option.some.inj (sourceP776L179S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0776Block0000.rowP776L179S4O0 p w inside
  · subst k
    have same : P776L179S5O0.box = b := Option.some.inj (sourceP776L179S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0776Block0000.rowP776L179S5O0 p w inside
  · subst k
    have same : P776L192S0O0.box = b := Option.some.inj (sourceP776L192S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0776Block0000.rowP776L192S0O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0776Block0000
