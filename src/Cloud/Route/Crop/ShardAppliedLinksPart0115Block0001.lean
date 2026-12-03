import Cloud.Route.Crop.AppliedLinksPart0115Block0001
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0115Block0001
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((115,354,2,0),P115L354S2O0.box),((115,354,5,0),P115L354S5O0.box),((115,354,8,0),P115L354S8O0.box),((115,354,9,0),P115L354S9O0.box),((115,395,0,0),P115L395S0O0.box),((115,395,1,0),P115L395S1O0.box),((115,471,0,0),P115L471S0O0.box),((115,471,1,0),P115L471S1O0.box),((115,471,2,0),P115L471S2O0.box),((115,472,0,0),P115L472S0O0.box),((115,472,1,0),P115L472S1O0.box),((115,472,2,0),P115L472S2O0.box),((115,472,3,0),P115L472S3O0.box),((115,472,4,0),P115L472S4O0.box),((115,472,5,0),P115L472S5O0.box),((115,472,6,0),P115L472S6O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP115L354S2O0 : source (115,354,2,0) = some P115L354S2O0.box := by decide +kernel
theorem sourceP115L354S5O0 : source (115,354,5,0) = some P115L354S5O0.box := by decide +kernel
theorem sourceP115L354S8O0 : source (115,354,8,0) = some P115L354S8O0.box := by decide +kernel
theorem sourceP115L354S9O0 : source (115,354,9,0) = some P115L354S9O0.box := by decide +kernel
theorem sourceP115L395S0O0 : source (115,395,0,0) = some P115L395S0O0.box := by decide +kernel
theorem sourceP115L395S1O0 : source (115,395,1,0) = some P115L395S1O0.box := by decide +kernel
theorem sourceP115L471S0O0 : source (115,471,0,0) = some P115L471S0O0.box := by decide +kernel
theorem sourceP115L471S1O0 : source (115,471,1,0) = some P115L471S1O0.box := by decide +kernel
theorem sourceP115L471S2O0 : source (115,471,2,0) = some P115L471S2O0.box := by decide +kernel
theorem sourceP115L472S0O0 : source (115,472,0,0) = some P115L472S0O0.box := by decide +kernel
theorem sourceP115L472S1O0 : source (115,472,1,0) = some P115L472S1O0.box := by decide +kernel
theorem sourceP115L472S2O0 : source (115,472,2,0) = some P115L472S2O0.box := by decide +kernel
theorem sourceP115L472S3O0 : source (115,472,3,0) = some P115L472S3O0.box := by decide +kernel
theorem sourceP115L472S4O0 : source (115,472,4,0) = some P115L472S4O0.box := by decide +kernel
theorem sourceP115L472S5O0 : source (115,472,5,0) = some P115L472S5O0.box := by decide +kernel
theorem sourceP115L472S6O0 : source (115,472,6,0) = some P115L472S6O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (115,354,2,0) ∨ k = (115,354,5,0) ∨ k = (115,354,8,0) ∨ k = (115,354,9,0) ∨ k = (115,395,0,0) ∨ k = (115,395,1,0) ∨ k = (115,471,0,0) ∨ k = (115,471,1,0) ∨ k = (115,471,2,0) ∨ k = (115,472,0,0) ∨ k = (115,472,1,0) ∨ k = (115,472,2,0) ∨ k = (115,472,3,0) ∨ k = (115,472,4,0) ∨ k = (115,472,5,0) ∨ k = (115,472,6,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0115.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P115L354S2O0.box = b := Option.some.inj (sourceP115L354S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0115Block0001.rowP115L354S2O0 p w inside
  · subst k
    have same : P115L354S5O0.box = b := Option.some.inj (sourceP115L354S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0115Block0001.rowP115L354S5O0 p w inside
  · subst k
    have same : P115L354S8O0.box = b := Option.some.inj (sourceP115L354S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0115Block0001.rowP115L354S8O0 p w inside
  · subst k
    have same : P115L354S9O0.box = b := Option.some.inj (sourceP115L354S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0115Block0001.rowP115L354S9O0 p w inside
  · subst k
    have same : P115L395S0O0.box = b := Option.some.inj (sourceP115L395S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0115Block0001.rowP115L395S0O0 p w inside
  · subst k
    have same : P115L395S1O0.box = b := Option.some.inj (sourceP115L395S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0115Block0001.rowP115L395S1O0 p w inside
  · subst k
    have same : P115L471S0O0.box = b := Option.some.inj (sourceP115L471S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0115Block0001.rowP115L471S0O0 p w inside
  · subst k
    have same : P115L471S1O0.box = b := Option.some.inj (sourceP115L471S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0115Block0001.rowP115L471S1O0 p w inside
  · subst k
    have same : P115L471S2O0.box = b := Option.some.inj (sourceP115L471S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0115Block0001.rowP115L471S2O0 p w inside
  · subst k
    have same : P115L472S0O0.box = b := Option.some.inj (sourceP115L472S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0115Block0001.rowP115L472S0O0 p w inside
  · subst k
    have same : P115L472S1O0.box = b := Option.some.inj (sourceP115L472S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0115Block0001.rowP115L472S1O0 p w inside
  · subst k
    have same : P115L472S2O0.box = b := Option.some.inj (sourceP115L472S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0115Block0001.rowP115L472S2O0 p w inside
  · subst k
    have same : P115L472S3O0.box = b := Option.some.inj (sourceP115L472S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0115Block0001.rowP115L472S3O0 p w inside
  · subst k
    have same : P115L472S4O0.box = b := Option.some.inj (sourceP115L472S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0115Block0001.rowP115L472S4O0 p w inside
  · subst k
    have same : P115L472S5O0.box = b := Option.some.inj (sourceP115L472S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0115Block0001.rowP115L472S5O0 p w inside
  · subst k
    have same : P115L472S6O0.box = b := Option.some.inj (sourceP115L472S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0115Block0001.rowP115L472S6O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0115Block0001
