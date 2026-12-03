import Cloud.Route.Crop.AppliedLinksPart0113Block0031
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0113Block0031
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((113,3632,9,0),P113L3632S9O0.box),((113,3646,1,0),P113L3646S1O0.box),((113,3651,5,0),P113L3651S5O0.box),((113,3651,6,0),P113L3651S6O0.box),((113,3653,1,0),P113L3653S1O0.box),((113,3655,2,0),P113L3655S2O0.box),((113,3655,3,0),P113L3655S3O0.box),((113,3658,4,0),P113L3658S4O0.box),((113,3658,5,0),P113L3658S5O0.box),((113,3658,15,0),P113L3658S15O0.box),((113,3664,0,0),P113L3664S0O0.box),((113,3664,1,0),P113L3664S1O0.box),((113,3672,3,0),P113L3672S3O0.box),((113,3672,4,0),P113L3672S4O0.box),((113,3677,0,0),P113L3677S0O0.box),((113,3677,1,0),P113L3677S1O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP113L3632S9O0 : source (113,3632,9,0) = some P113L3632S9O0.box := by decide +kernel
theorem sourceP113L3646S1O0 : source (113,3646,1,0) = some P113L3646S1O0.box := by decide +kernel
theorem sourceP113L3651S5O0 : source (113,3651,5,0) = some P113L3651S5O0.box := by decide +kernel
theorem sourceP113L3651S6O0 : source (113,3651,6,0) = some P113L3651S6O0.box := by decide +kernel
theorem sourceP113L3653S1O0 : source (113,3653,1,0) = some P113L3653S1O0.box := by decide +kernel
theorem sourceP113L3655S2O0 : source (113,3655,2,0) = some P113L3655S2O0.box := by decide +kernel
theorem sourceP113L3655S3O0 : source (113,3655,3,0) = some P113L3655S3O0.box := by decide +kernel
theorem sourceP113L3658S4O0 : source (113,3658,4,0) = some P113L3658S4O0.box := by decide +kernel
theorem sourceP113L3658S5O0 : source (113,3658,5,0) = some P113L3658S5O0.box := by decide +kernel
theorem sourceP113L3658S15O0 : source (113,3658,15,0) = some P113L3658S15O0.box := by decide +kernel
theorem sourceP113L3664S0O0 : source (113,3664,0,0) = some P113L3664S0O0.box := by decide +kernel
theorem sourceP113L3664S1O0 : source (113,3664,1,0) = some P113L3664S1O0.box := by decide +kernel
theorem sourceP113L3672S3O0 : source (113,3672,3,0) = some P113L3672S3O0.box := by decide +kernel
theorem sourceP113L3672S4O0 : source (113,3672,4,0) = some P113L3672S4O0.box := by decide +kernel
theorem sourceP113L3677S0O0 : source (113,3677,0,0) = some P113L3677S0O0.box := by decide +kernel
theorem sourceP113L3677S1O0 : source (113,3677,1,0) = some P113L3677S1O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (113,3632,9,0) ∨ k = (113,3646,1,0) ∨ k = (113,3651,5,0) ∨ k = (113,3651,6,0) ∨ k = (113,3653,1,0) ∨ k = (113,3655,2,0) ∨ k = (113,3655,3,0) ∨ k = (113,3658,4,0) ∨ k = (113,3658,5,0) ∨ k = (113,3658,15,0) ∨ k = (113,3664,0,0) ∨ k = (113,3664,1,0) ∨ k = (113,3672,3,0) ∨ k = (113,3672,4,0) ∨ k = (113,3677,0,0) ∨ k = (113,3677,1,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0113.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P113L3632S9O0.box = b := Option.some.inj (sourceP113L3632S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0031.rowP113L3632S9O0 p w inside
  · subst k
    have same : P113L3646S1O0.box = b := Option.some.inj (sourceP113L3646S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0031.rowP113L3646S1O0 p w inside
  · subst k
    have same : P113L3651S5O0.box = b := Option.some.inj (sourceP113L3651S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0031.rowP113L3651S5O0 p w inside
  · subst k
    have same : P113L3651S6O0.box = b := Option.some.inj (sourceP113L3651S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0031.rowP113L3651S6O0 p w inside
  · subst k
    have same : P113L3653S1O0.box = b := Option.some.inj (sourceP113L3653S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0031.rowP113L3653S1O0 p w inside
  · subst k
    have same : P113L3655S2O0.box = b := Option.some.inj (sourceP113L3655S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0031.rowP113L3655S2O0 p w inside
  · subst k
    have same : P113L3655S3O0.box = b := Option.some.inj (sourceP113L3655S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0031.rowP113L3655S3O0 p w inside
  · subst k
    have same : P113L3658S4O0.box = b := Option.some.inj (sourceP113L3658S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0031.rowP113L3658S4O0 p w inside
  · subst k
    have same : P113L3658S5O0.box = b := Option.some.inj (sourceP113L3658S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0031.rowP113L3658S5O0 p w inside
  · subst k
    have same : P113L3658S15O0.box = b := Option.some.inj (sourceP113L3658S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0031.rowP113L3658S15O0 p w inside
  · subst k
    have same : P113L3664S0O0.box = b := Option.some.inj (sourceP113L3664S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0031.rowP113L3664S0O0 p w inside
  · subst k
    have same : P113L3664S1O0.box = b := Option.some.inj (sourceP113L3664S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0031.rowP113L3664S1O0 p w inside
  · subst k
    have same : P113L3672S3O0.box = b := Option.some.inj (sourceP113L3672S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0031.rowP113L3672S3O0 p w inside
  · subst k
    have same : P113L3672S4O0.box = b := Option.some.inj (sourceP113L3672S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0031.rowP113L3672S4O0 p w inside
  · subst k
    have same : P113L3677S0O0.box = b := Option.some.inj (sourceP113L3677S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0031.rowP113L3677S0O0 p w inside
  · subst k
    have same : P113L3677S1O0.box = b := Option.some.inj (sourceP113L3677S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0031.rowP113L3677S1O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0113Block0031
