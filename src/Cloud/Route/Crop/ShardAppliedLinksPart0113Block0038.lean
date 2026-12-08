import Cloud.Route.Crop.AppliedLinksPart0113Block0038
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0113Block0038
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((113,4567,4,0),P113L4567S4O0.box),((113,4567,5,0),P113L4567S5O0.box),((113,4571,1,0),P113L4571S1O0.box),((113,4571,2,0),P113L4571S2O0.box),((113,4571,3,0),P113L4571S3O0.box),((113,4571,4,0),P113L4571S4O0.box),((113,4571,5,0),P113L4571S5O0.box),((113,4907,0,0),P113L4907S0O0.box),((113,5187,1,0),P113L5187S1O0.box),((113,5187,2,0),P113L5187S2O0.box),((113,5187,3,0),P113L5187S3O0.box),((113,5187,4,0),P113L5187S4O0.box),((113,5187,5,0),P113L5187S5O0.box),((113,5187,6,0),P113L5187S6O0.box),((113,5222,0,0),P113L5222S0O0.box),((113,5222,1,0),P113L5222S1O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP113L4567S4O0 : source (113,4567,4,0) = some P113L4567S4O0.box := by decide +kernel
theorem sourceP113L4567S5O0 : source (113,4567,5,0) = some P113L4567S5O0.box := by decide +kernel
theorem sourceP113L4571S1O0 : source (113,4571,1,0) = some P113L4571S1O0.box := by decide +kernel
theorem sourceP113L4571S2O0 : source (113,4571,2,0) = some P113L4571S2O0.box := by decide +kernel
theorem sourceP113L4571S3O0 : source (113,4571,3,0) = some P113L4571S3O0.box := by decide +kernel
theorem sourceP113L4571S4O0 : source (113,4571,4,0) = some P113L4571S4O0.box := by decide +kernel
theorem sourceP113L4571S5O0 : source (113,4571,5,0) = some P113L4571S5O0.box := by decide +kernel
theorem sourceP113L4907S0O0 : source (113,4907,0,0) = some P113L4907S0O0.box := by decide +kernel
theorem sourceP113L5187S1O0 : source (113,5187,1,0) = some P113L5187S1O0.box := by decide +kernel
theorem sourceP113L5187S2O0 : source (113,5187,2,0) = some P113L5187S2O0.box := by decide +kernel
theorem sourceP113L5187S3O0 : source (113,5187,3,0) = some P113L5187S3O0.box := by decide +kernel
theorem sourceP113L5187S4O0 : source (113,5187,4,0) = some P113L5187S4O0.box := by decide +kernel
theorem sourceP113L5187S5O0 : source (113,5187,5,0) = some P113L5187S5O0.box := by decide +kernel
theorem sourceP113L5187S6O0 : source (113,5187,6,0) = some P113L5187S6O0.box := by decide +kernel
theorem sourceP113L5222S0O0 : source (113,5222,0,0) = some P113L5222S0O0.box := by decide +kernel
theorem sourceP113L5222S1O0 : source (113,5222,1,0) = some P113L5222S1O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (113,4567,4,0) ∨ k = (113,4567,5,0) ∨ k = (113,4571,1,0) ∨ k = (113,4571,2,0) ∨ k = (113,4571,3,0) ∨ k = (113,4571,4,0) ∨ k = (113,4571,5,0) ∨ k = (113,4907,0,0) ∨ k = (113,5187,1,0) ∨ k = (113,5187,2,0) ∨ k = (113,5187,3,0) ∨ k = (113,5187,4,0) ∨ k = (113,5187,5,0) ∨ k = (113,5187,6,0) ∨ k = (113,5222,0,0) ∨ k = (113,5222,1,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0113.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P113L4567S4O0.box = b := Option.some.inj (sourceP113L4567S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0038.rowP113L4567S4O0 p w inside
  · subst k
    have same : P113L4567S5O0.box = b := Option.some.inj (sourceP113L4567S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0038.rowP113L4567S5O0 p w inside
  · subst k
    have same : P113L4571S1O0.box = b := Option.some.inj (sourceP113L4571S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0038.rowP113L4571S1O0 p w inside
  · subst k
    have same : P113L4571S2O0.box = b := Option.some.inj (sourceP113L4571S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0038.rowP113L4571S2O0 p w inside
  · subst k
    have same : P113L4571S3O0.box = b := Option.some.inj (sourceP113L4571S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0038.rowP113L4571S3O0 p w inside
  · subst k
    have same : P113L4571S4O0.box = b := Option.some.inj (sourceP113L4571S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0038.rowP113L4571S4O0 p w inside
  · subst k
    have same : P113L4571S5O0.box = b := Option.some.inj (sourceP113L4571S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0038.rowP113L4571S5O0 p w inside
  · subst k
    have same : P113L4907S0O0.box = b := Option.some.inj (sourceP113L4907S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0038.rowP113L4907S0O0 p w inside
  · subst k
    have same : P113L5187S1O0.box = b := Option.some.inj (sourceP113L5187S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0038.rowP113L5187S1O0 p w inside
  · subst k
    have same : P113L5187S2O0.box = b := Option.some.inj (sourceP113L5187S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0038.rowP113L5187S2O0 p w inside
  · subst k
    have same : P113L5187S3O0.box = b := Option.some.inj (sourceP113L5187S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0038.rowP113L5187S3O0 p w inside
  · subst k
    have same : P113L5187S4O0.box = b := Option.some.inj (sourceP113L5187S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0038.rowP113L5187S4O0 p w inside
  · subst k
    have same : P113L5187S5O0.box = b := Option.some.inj (sourceP113L5187S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0038.rowP113L5187S5O0 p w inside
  · subst k
    have same : P113L5187S6O0.box = b := Option.some.inj (sourceP113L5187S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0038.rowP113L5187S6O0 p w inside
  · subst k
    have same : P113L5222S0O0.box = b := Option.some.inj (sourceP113L5222S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0038.rowP113L5222S0O0 p w inside
  · subst k
    have same : P113L5222S1O0.box = b := Option.some.inj (sourceP113L5222S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0038.rowP113L5222S1O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0113Block0038
