import Cloud.Route.Crop.AppliedLinksPart0880Block0026
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0880Block0026
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((880,12696,12,0),P880L12696S12O0.box),((880,12696,14,0),P880L12696S14O0.box),((880,12696,15,0),P880L12696S15O0.box),((880,12696,19,0),P880L12696S19O0.box),((880,12753,2,0),P880L12753S2O0.box),((880,12784,0,0),P880L12784S0O0.box),((880,12784,8,0),P880L12784S8O0.box),((880,12784,24,0),P880L12784S24O0.box),((880,12844,0,0),P880L12844S0O0.box),((880,12844,3,0),P880L12844S3O0.box),((880,12844,14,0),P880L12844S14O0.box),((880,12844,15,0),P880L12844S15O0.box),((880,12844,18,0),P880L12844S18O0.box),((880,12844,19,0),P880L12844S19O0.box),((880,12858,0,0),P880L12858S0O0.box),((880,12858,2,0),P880L12858S2O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP880L12696S12O0 : source (880,12696,12,0) = some P880L12696S12O0.box := by decide +kernel
theorem sourceP880L12696S14O0 : source (880,12696,14,0) = some P880L12696S14O0.box := by decide +kernel
theorem sourceP880L12696S15O0 : source (880,12696,15,0) = some P880L12696S15O0.box := by decide +kernel
theorem sourceP880L12696S19O0 : source (880,12696,19,0) = some P880L12696S19O0.box := by decide +kernel
theorem sourceP880L12753S2O0 : source (880,12753,2,0) = some P880L12753S2O0.box := by decide +kernel
theorem sourceP880L12784S0O0 : source (880,12784,0,0) = some P880L12784S0O0.box := by decide +kernel
theorem sourceP880L12784S8O0 : source (880,12784,8,0) = some P880L12784S8O0.box := by decide +kernel
theorem sourceP880L12784S24O0 : source (880,12784,24,0) = some P880L12784S24O0.box := by decide +kernel
theorem sourceP880L12844S0O0 : source (880,12844,0,0) = some P880L12844S0O0.box := by decide +kernel
theorem sourceP880L12844S3O0 : source (880,12844,3,0) = some P880L12844S3O0.box := by decide +kernel
theorem sourceP880L12844S14O0 : source (880,12844,14,0) = some P880L12844S14O0.box := by decide +kernel
theorem sourceP880L12844S15O0 : source (880,12844,15,0) = some P880L12844S15O0.box := by decide +kernel
theorem sourceP880L12844S18O0 : source (880,12844,18,0) = some P880L12844S18O0.box := by decide +kernel
theorem sourceP880L12844S19O0 : source (880,12844,19,0) = some P880L12844S19O0.box := by decide +kernel
theorem sourceP880L12858S0O0 : source (880,12858,0,0) = some P880L12858S0O0.box := by decide +kernel
theorem sourceP880L12858S2O0 : source (880,12858,2,0) = some P880L12858S2O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (880,12696,12,0) ∨ k = (880,12696,14,0) ∨ k = (880,12696,15,0) ∨ k = (880,12696,19,0) ∨ k = (880,12753,2,0) ∨ k = (880,12784,0,0) ∨ k = (880,12784,8,0) ∨ k = (880,12784,24,0) ∨ k = (880,12844,0,0) ∨ k = (880,12844,3,0) ∨ k = (880,12844,14,0) ∨ k = (880,12844,15,0) ∨ k = (880,12844,18,0) ∨ k = (880,12844,19,0) ∨ k = (880,12858,0,0) ∨ k = (880,12858,2,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0880.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P880L12696S12O0.box = b := Option.some.inj (sourceP880L12696S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0026.rowP880L12696S12O0 p w inside
  · subst k
    have same : P880L12696S14O0.box = b := Option.some.inj (sourceP880L12696S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0026.rowP880L12696S14O0 p w inside
  · subst k
    have same : P880L12696S15O0.box = b := Option.some.inj (sourceP880L12696S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0026.rowP880L12696S15O0 p w inside
  · subst k
    have same : P880L12696S19O0.box = b := Option.some.inj (sourceP880L12696S19O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0026.rowP880L12696S19O0 p w inside
  · subst k
    have same : P880L12753S2O0.box = b := Option.some.inj (sourceP880L12753S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0026.rowP880L12753S2O0 p w inside
  · subst k
    have same : P880L12784S0O0.box = b := Option.some.inj (sourceP880L12784S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0026.rowP880L12784S0O0 p w inside
  · subst k
    have same : P880L12784S8O0.box = b := Option.some.inj (sourceP880L12784S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0026.rowP880L12784S8O0 p w inside
  · subst k
    have same : P880L12784S24O0.box = b := Option.some.inj (sourceP880L12784S24O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0026.rowP880L12784S24O0 p w inside
  · subst k
    have same : P880L12844S0O0.box = b := Option.some.inj (sourceP880L12844S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0026.rowP880L12844S0O0 p w inside
  · subst k
    have same : P880L12844S3O0.box = b := Option.some.inj (sourceP880L12844S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0026.rowP880L12844S3O0 p w inside
  · subst k
    have same : P880L12844S14O0.box = b := Option.some.inj (sourceP880L12844S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0026.rowP880L12844S14O0 p w inside
  · subst k
    have same : P880L12844S15O0.box = b := Option.some.inj (sourceP880L12844S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0026.rowP880L12844S15O0 p w inside
  · subst k
    have same : P880L12844S18O0.box = b := Option.some.inj (sourceP880L12844S18O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0026.rowP880L12844S18O0 p w inside
  · subst k
    have same : P880L12844S19O0.box = b := Option.some.inj (sourceP880L12844S19O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0026.rowP880L12844S19O0 p w inside
  · subst k
    have same : P880L12858S0O0.box = b := Option.some.inj (sourceP880L12858S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0026.rowP880L12858S0O0 p w inside
  · subst k
    have same : P880L12858S2O0.box = b := Option.some.inj (sourceP880L12858S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0880Block0026.rowP880L12858S2O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0880Block0026
