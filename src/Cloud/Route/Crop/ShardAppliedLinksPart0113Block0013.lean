import Cloud.Route.Crop.AppliedLinksPart0113Block0013
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0113Block0013
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((113,1163,0,0),P113L1163S0O0.box),((113,1164,0,0),P113L1164S0O0.box),((113,1164,1,0),P113L1164S1O0.box),((113,1166,0,0),P113L1166S0O0.box),((113,1166,1,0),P113L1166S1O0.box),((113,1166,2,0),P113L1166S2O0.box),((113,1166,3,0),P113L1166S3O0.box),((113,1167,0,0),P113L1167S0O0.box),((113,1167,1,0),P113L1167S1O0.box),((113,1167,2,0),P113L1167S2O0.box),((113,1167,3,0),P113L1167S3O0.box),((113,1169,0,0),P113L1169S0O0.box),((113,1172,3,0),P113L1172S3O0.box),((113,1187,0,0),P113L1187S0O0.box),((113,1187,1,0),P113L1187S1O0.box),((113,1189,0,0),P113L1189S0O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP113L1163S0O0 : source (113,1163,0,0) = some P113L1163S0O0.box := by decide +kernel
theorem sourceP113L1164S0O0 : source (113,1164,0,0) = some P113L1164S0O0.box := by decide +kernel
theorem sourceP113L1164S1O0 : source (113,1164,1,0) = some P113L1164S1O0.box := by decide +kernel
theorem sourceP113L1166S0O0 : source (113,1166,0,0) = some P113L1166S0O0.box := by decide +kernel
theorem sourceP113L1166S1O0 : source (113,1166,1,0) = some P113L1166S1O0.box := by decide +kernel
theorem sourceP113L1166S2O0 : source (113,1166,2,0) = some P113L1166S2O0.box := by decide +kernel
theorem sourceP113L1166S3O0 : source (113,1166,3,0) = some P113L1166S3O0.box := by decide +kernel
theorem sourceP113L1167S0O0 : source (113,1167,0,0) = some P113L1167S0O0.box := by decide +kernel
theorem sourceP113L1167S1O0 : source (113,1167,1,0) = some P113L1167S1O0.box := by decide +kernel
theorem sourceP113L1167S2O0 : source (113,1167,2,0) = some P113L1167S2O0.box := by decide +kernel
theorem sourceP113L1167S3O0 : source (113,1167,3,0) = some P113L1167S3O0.box := by decide +kernel
theorem sourceP113L1169S0O0 : source (113,1169,0,0) = some P113L1169S0O0.box := by decide +kernel
theorem sourceP113L1172S3O0 : source (113,1172,3,0) = some P113L1172S3O0.box := by decide +kernel
theorem sourceP113L1187S0O0 : source (113,1187,0,0) = some P113L1187S0O0.box := by decide +kernel
theorem sourceP113L1187S1O0 : source (113,1187,1,0) = some P113L1187S1O0.box := by decide +kernel
theorem sourceP113L1189S0O0 : source (113,1189,0,0) = some P113L1189S0O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (113,1163,0,0) ∨ k = (113,1164,0,0) ∨ k = (113,1164,1,0) ∨ k = (113,1166,0,0) ∨ k = (113,1166,1,0) ∨ k = (113,1166,2,0) ∨ k = (113,1166,3,0) ∨ k = (113,1167,0,0) ∨ k = (113,1167,1,0) ∨ k = (113,1167,2,0) ∨ k = (113,1167,3,0) ∨ k = (113,1169,0,0) ∨ k = (113,1172,3,0) ∨ k = (113,1187,0,0) ∨ k = (113,1187,1,0) ∨ k = (113,1189,0,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0113.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P113L1163S0O0.box = b := Option.some.inj (sourceP113L1163S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0013.rowP113L1163S0O0 p w inside
  · subst k
    have same : P113L1164S0O0.box = b := Option.some.inj (sourceP113L1164S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0013.rowP113L1164S0O0 p w inside
  · subst k
    have same : P113L1164S1O0.box = b := Option.some.inj (sourceP113L1164S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0013.rowP113L1164S1O0 p w inside
  · subst k
    have same : P113L1166S0O0.box = b := Option.some.inj (sourceP113L1166S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0013.rowP113L1166S0O0 p w inside
  · subst k
    have same : P113L1166S1O0.box = b := Option.some.inj (sourceP113L1166S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0013.rowP113L1166S1O0 p w inside
  · subst k
    have same : P113L1166S2O0.box = b := Option.some.inj (sourceP113L1166S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0013.rowP113L1166S2O0 p w inside
  · subst k
    have same : P113L1166S3O0.box = b := Option.some.inj (sourceP113L1166S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0013.rowP113L1166S3O0 p w inside
  · subst k
    have same : P113L1167S0O0.box = b := Option.some.inj (sourceP113L1167S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0013.rowP113L1167S0O0 p w inside
  · subst k
    have same : P113L1167S1O0.box = b := Option.some.inj (sourceP113L1167S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0013.rowP113L1167S1O0 p w inside
  · subst k
    have same : P113L1167S2O0.box = b := Option.some.inj (sourceP113L1167S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0013.rowP113L1167S2O0 p w inside
  · subst k
    have same : P113L1167S3O0.box = b := Option.some.inj (sourceP113L1167S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0013.rowP113L1167S3O0 p w inside
  · subst k
    have same : P113L1169S0O0.box = b := Option.some.inj (sourceP113L1169S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0013.rowP113L1169S0O0 p w inside
  · subst k
    have same : P113L1172S3O0.box = b := Option.some.inj (sourceP113L1172S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0013.rowP113L1172S3O0 p w inside
  · subst k
    have same : P113L1187S0O0.box = b := Option.some.inj (sourceP113L1187S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0013.rowP113L1187S0O0 p w inside
  · subst k
    have same : P113L1187S1O0.box = b := Option.some.inj (sourceP113L1187S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0013.rowP113L1187S1O0 p w inside
  · subst k
    have same : P113L1189S0O0.box = b := Option.some.inj (sourceP113L1189S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0013.rowP113L1189S0O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0113Block0013
