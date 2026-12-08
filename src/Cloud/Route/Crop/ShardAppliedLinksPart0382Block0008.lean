import Cloud.Route.Crop.AppliedLinksPart0382Block0008
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0382Block0008
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((382,4412,3,0),P382L4412S3O0.box),((382,4412,10,0),P382L4412S10O0.box),((382,4412,12,0),P382L4412S12O0.box),((382,4412,27,0),P382L4412S27O0.box),((382,4412,32,0),P382L4412S32O0.box),((382,4422,0,0),P382L4422S0O0.box),((382,4422,2,0),P382L4422S2O0.box),((382,4438,0,0),P382L4438S0O0.box),((382,4439,0,0),P382L4439S0O0.box),((382,4439,4,0),P382L4439S4O0.box),((382,4439,5,0),P382L4439S5O0.box),((382,4439,6,0),P382L4439S6O0.box),((382,4439,7,0),P382L4439S7O0.box),((382,4493,7,0),P382L4493S7O0.box),((382,4660,1,0),P382L4660S1O0.box),((382,4672,2,0),P382L4672S2O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP382L4412S3O0 : source (382,4412,3,0) = some P382L4412S3O0.box := by decide +kernel
theorem sourceP382L4412S10O0 : source (382,4412,10,0) = some P382L4412S10O0.box := by decide +kernel
theorem sourceP382L4412S12O0 : source (382,4412,12,0) = some P382L4412S12O0.box := by decide +kernel
theorem sourceP382L4412S27O0 : source (382,4412,27,0) = some P382L4412S27O0.box := by decide +kernel
theorem sourceP382L4412S32O0 : source (382,4412,32,0) = some P382L4412S32O0.box := by decide +kernel
theorem sourceP382L4422S0O0 : source (382,4422,0,0) = some P382L4422S0O0.box := by decide +kernel
theorem sourceP382L4422S2O0 : source (382,4422,2,0) = some P382L4422S2O0.box := by decide +kernel
theorem sourceP382L4438S0O0 : source (382,4438,0,0) = some P382L4438S0O0.box := by decide +kernel
theorem sourceP382L4439S0O0 : source (382,4439,0,0) = some P382L4439S0O0.box := by decide +kernel
theorem sourceP382L4439S4O0 : source (382,4439,4,0) = some P382L4439S4O0.box := by decide +kernel
theorem sourceP382L4439S5O0 : source (382,4439,5,0) = some P382L4439S5O0.box := by decide +kernel
theorem sourceP382L4439S6O0 : source (382,4439,6,0) = some P382L4439S6O0.box := by decide +kernel
theorem sourceP382L4439S7O0 : source (382,4439,7,0) = some P382L4439S7O0.box := by decide +kernel
theorem sourceP382L4493S7O0 : source (382,4493,7,0) = some P382L4493S7O0.box := by decide +kernel
theorem sourceP382L4660S1O0 : source (382,4660,1,0) = some P382L4660S1O0.box := by decide +kernel
theorem sourceP382L4672S2O0 : source (382,4672,2,0) = some P382L4672S2O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (382,4412,3,0) ∨ k = (382,4412,10,0) ∨ k = (382,4412,12,0) ∨ k = (382,4412,27,0) ∨ k = (382,4412,32,0) ∨ k = (382,4422,0,0) ∨ k = (382,4422,2,0) ∨ k = (382,4438,0,0) ∨ k = (382,4439,0,0) ∨ k = (382,4439,4,0) ∨ k = (382,4439,5,0) ∨ k = (382,4439,6,0) ∨ k = (382,4439,7,0) ∨ k = (382,4493,7,0) ∨ k = (382,4660,1,0) ∨ k = (382,4672,2,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0382.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P382L4412S3O0.box = b := Option.some.inj (sourceP382L4412S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0008.rowP382L4412S3O0 p w inside
  · subst k
    have same : P382L4412S10O0.box = b := Option.some.inj (sourceP382L4412S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0008.rowP382L4412S10O0 p w inside
  · subst k
    have same : P382L4412S12O0.box = b := Option.some.inj (sourceP382L4412S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0008.rowP382L4412S12O0 p w inside
  · subst k
    have same : P382L4412S27O0.box = b := Option.some.inj (sourceP382L4412S27O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0008.rowP382L4412S27O0 p w inside
  · subst k
    have same : P382L4412S32O0.box = b := Option.some.inj (sourceP382L4412S32O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0008.rowP382L4412S32O0 p w inside
  · subst k
    have same : P382L4422S0O0.box = b := Option.some.inj (sourceP382L4422S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0008.rowP382L4422S0O0 p w inside
  · subst k
    have same : P382L4422S2O0.box = b := Option.some.inj (sourceP382L4422S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0008.rowP382L4422S2O0 p w inside
  · subst k
    have same : P382L4438S0O0.box = b := Option.some.inj (sourceP382L4438S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0008.rowP382L4438S0O0 p w inside
  · subst k
    have same : P382L4439S0O0.box = b := Option.some.inj (sourceP382L4439S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0008.rowP382L4439S0O0 p w inside
  · subst k
    have same : P382L4439S4O0.box = b := Option.some.inj (sourceP382L4439S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0008.rowP382L4439S4O0 p w inside
  · subst k
    have same : P382L4439S5O0.box = b := Option.some.inj (sourceP382L4439S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0008.rowP382L4439S5O0 p w inside
  · subst k
    have same : P382L4439S6O0.box = b := Option.some.inj (sourceP382L4439S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0008.rowP382L4439S6O0 p w inside
  · subst k
    have same : P382L4439S7O0.box = b := Option.some.inj (sourceP382L4439S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0008.rowP382L4439S7O0 p w inside
  · subst k
    have same : P382L4493S7O0.box = b := Option.some.inj (sourceP382L4493S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0008.rowP382L4493S7O0 p w inside
  · subst k
    have same : P382L4660S1O0.box = b := Option.some.inj (sourceP382L4660S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0008.rowP382L4660S1O0 p w inside
  · subst k
    have same : P382L4672S2O0.box = b := Option.some.inj (sourceP382L4672S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0382Block0008.rowP382L4672S2O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0382Block0008
