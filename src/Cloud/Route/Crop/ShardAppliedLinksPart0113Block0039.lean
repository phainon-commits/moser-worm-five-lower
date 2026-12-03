import Cloud.Route.Crop.AppliedLinksPart0113Block0039
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0113Block0039
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((113,5222,2,0),P113L5222S2O0.box),((113,5223,1,0),P113L5223S1O0.box),((113,5223,3,0),P113L5223S3O0.box),((113,5264,0,0),P113L5264S0O0.box),((113,5270,2,0),P113L5270S2O0.box),((113,5273,0,0),P113L5273S0O0.box),((113,5273,2,0),P113L5273S2O0.box),((113,5325,7,0),P113L5325S7O0.box),((113,5325,8,0),P113L5325S8O0.box),((113,5325,9,0),P113L5325S9O0.box),((113,5325,10,0),P113L5325S10O0.box),((113,5325,11,0),P113L5325S11O0.box),((113,5325,12,0),P113L5325S12O0.box),((113,5362,0,0),P113L5362S0O0.box),((113,5414,3,0),P113L5414S3O0.box),((113,5414,4,0),P113L5414S4O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP113L5222S2O0 : source (113,5222,2,0) = some P113L5222S2O0.box := by decide +kernel
theorem sourceP113L5223S1O0 : source (113,5223,1,0) = some P113L5223S1O0.box := by decide +kernel
theorem sourceP113L5223S3O0 : source (113,5223,3,0) = some P113L5223S3O0.box := by decide +kernel
theorem sourceP113L5264S0O0 : source (113,5264,0,0) = some P113L5264S0O0.box := by decide +kernel
theorem sourceP113L5270S2O0 : source (113,5270,2,0) = some P113L5270S2O0.box := by decide +kernel
theorem sourceP113L5273S0O0 : source (113,5273,0,0) = some P113L5273S0O0.box := by decide +kernel
theorem sourceP113L5273S2O0 : source (113,5273,2,0) = some P113L5273S2O0.box := by decide +kernel
theorem sourceP113L5325S7O0 : source (113,5325,7,0) = some P113L5325S7O0.box := by decide +kernel
theorem sourceP113L5325S8O0 : source (113,5325,8,0) = some P113L5325S8O0.box := by decide +kernel
theorem sourceP113L5325S9O0 : source (113,5325,9,0) = some P113L5325S9O0.box := by decide +kernel
theorem sourceP113L5325S10O0 : source (113,5325,10,0) = some P113L5325S10O0.box := by decide +kernel
theorem sourceP113L5325S11O0 : source (113,5325,11,0) = some P113L5325S11O0.box := by decide +kernel
theorem sourceP113L5325S12O0 : source (113,5325,12,0) = some P113L5325S12O0.box := by decide +kernel
theorem sourceP113L5362S0O0 : source (113,5362,0,0) = some P113L5362S0O0.box := by decide +kernel
theorem sourceP113L5414S3O0 : source (113,5414,3,0) = some P113L5414S3O0.box := by decide +kernel
theorem sourceP113L5414S4O0 : source (113,5414,4,0) = some P113L5414S4O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (113,5222,2,0) ∨ k = (113,5223,1,0) ∨ k = (113,5223,3,0) ∨ k = (113,5264,0,0) ∨ k = (113,5270,2,0) ∨ k = (113,5273,0,0) ∨ k = (113,5273,2,0) ∨ k = (113,5325,7,0) ∨ k = (113,5325,8,0) ∨ k = (113,5325,9,0) ∨ k = (113,5325,10,0) ∨ k = (113,5325,11,0) ∨ k = (113,5325,12,0) ∨ k = (113,5362,0,0) ∨ k = (113,5414,3,0) ∨ k = (113,5414,4,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0113.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P113L5222S2O0.box = b := Option.some.inj (sourceP113L5222S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0039.rowP113L5222S2O0 p w inside
  · subst k
    have same : P113L5223S1O0.box = b := Option.some.inj (sourceP113L5223S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0039.rowP113L5223S1O0 p w inside
  · subst k
    have same : P113L5223S3O0.box = b := Option.some.inj (sourceP113L5223S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0039.rowP113L5223S3O0 p w inside
  · subst k
    have same : P113L5264S0O0.box = b := Option.some.inj (sourceP113L5264S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0039.rowP113L5264S0O0 p w inside
  · subst k
    have same : P113L5270S2O0.box = b := Option.some.inj (sourceP113L5270S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0039.rowP113L5270S2O0 p w inside
  · subst k
    have same : P113L5273S0O0.box = b := Option.some.inj (sourceP113L5273S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0039.rowP113L5273S0O0 p w inside
  · subst k
    have same : P113L5273S2O0.box = b := Option.some.inj (sourceP113L5273S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0039.rowP113L5273S2O0 p w inside
  · subst k
    have same : P113L5325S7O0.box = b := Option.some.inj (sourceP113L5325S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0039.rowP113L5325S7O0 p w inside
  · subst k
    have same : P113L5325S8O0.box = b := Option.some.inj (sourceP113L5325S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0039.rowP113L5325S8O0 p w inside
  · subst k
    have same : P113L5325S9O0.box = b := Option.some.inj (sourceP113L5325S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0039.rowP113L5325S9O0 p w inside
  · subst k
    have same : P113L5325S10O0.box = b := Option.some.inj (sourceP113L5325S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0039.rowP113L5325S10O0 p w inside
  · subst k
    have same : P113L5325S11O0.box = b := Option.some.inj (sourceP113L5325S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0039.rowP113L5325S11O0 p w inside
  · subst k
    have same : P113L5325S12O0.box = b := Option.some.inj (sourceP113L5325S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0039.rowP113L5325S12O0 p w inside
  · subst k
    have same : P113L5362S0O0.box = b := Option.some.inj (sourceP113L5362S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0039.rowP113L5362S0O0 p w inside
  · subst k
    have same : P113L5414S3O0.box = b := Option.some.inj (sourceP113L5414S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0039.rowP113L5414S3O0 p w inside
  · subst k
    have same : P113L5414S4O0.box = b := Option.some.inj (sourceP113L5414S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0039.rowP113L5414S4O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0113Block0039
