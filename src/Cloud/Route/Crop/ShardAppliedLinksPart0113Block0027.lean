import Cloud.Route.Crop.AppliedLinksPart0113Block0027
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0113Block0027
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((113,2894,3,0),P113L2894S3O0.box),((113,2894,4,0),P113L2894S4O0.box),((113,2905,1,0),P113L2905S1O0.box),((113,2905,2,0),P113L2905S2O0.box),((113,2905,3,0),P113L2905S3O0.box),((113,2916,0,0),P113L2916S0O0.box),((113,2916,2,0),P113L2916S2O0.box),((113,2916,3,0),P113L2916S3O0.box),((113,2934,0,0),P113L2934S0O0.box),((113,2940,2,0),P113L2940S2O0.box),((113,2940,7,0),P113L2940S7O0.box),((113,2940,8,0),P113L2940S8O0.box),((113,2944,0,0),P113L2944S0O0.box),((113,2956,0,0),P113L2956S0O0.box),((113,2965,0,0),P113L2965S0O0.box),((113,2965,1,0),P113L2965S1O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP113L2894S3O0 : source (113,2894,3,0) = some P113L2894S3O0.box := by decide +kernel
theorem sourceP113L2894S4O0 : source (113,2894,4,0) = some P113L2894S4O0.box := by decide +kernel
theorem sourceP113L2905S1O0 : source (113,2905,1,0) = some P113L2905S1O0.box := by decide +kernel
theorem sourceP113L2905S2O0 : source (113,2905,2,0) = some P113L2905S2O0.box := by decide +kernel
theorem sourceP113L2905S3O0 : source (113,2905,3,0) = some P113L2905S3O0.box := by decide +kernel
theorem sourceP113L2916S0O0 : source (113,2916,0,0) = some P113L2916S0O0.box := by decide +kernel
theorem sourceP113L2916S2O0 : source (113,2916,2,0) = some P113L2916S2O0.box := by decide +kernel
theorem sourceP113L2916S3O0 : source (113,2916,3,0) = some P113L2916S3O0.box := by decide +kernel
theorem sourceP113L2934S0O0 : source (113,2934,0,0) = some P113L2934S0O0.box := by decide +kernel
theorem sourceP113L2940S2O0 : source (113,2940,2,0) = some P113L2940S2O0.box := by decide +kernel
theorem sourceP113L2940S7O0 : source (113,2940,7,0) = some P113L2940S7O0.box := by decide +kernel
theorem sourceP113L2940S8O0 : source (113,2940,8,0) = some P113L2940S8O0.box := by decide +kernel
theorem sourceP113L2944S0O0 : source (113,2944,0,0) = some P113L2944S0O0.box := by decide +kernel
theorem sourceP113L2956S0O0 : source (113,2956,0,0) = some P113L2956S0O0.box := by decide +kernel
theorem sourceP113L2965S0O0 : source (113,2965,0,0) = some P113L2965S0O0.box := by decide +kernel
theorem sourceP113L2965S1O0 : source (113,2965,1,0) = some P113L2965S1O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (113,2894,3,0) ∨ k = (113,2894,4,0) ∨ k = (113,2905,1,0) ∨ k = (113,2905,2,0) ∨ k = (113,2905,3,0) ∨ k = (113,2916,0,0) ∨ k = (113,2916,2,0) ∨ k = (113,2916,3,0) ∨ k = (113,2934,0,0) ∨ k = (113,2940,2,0) ∨ k = (113,2940,7,0) ∨ k = (113,2940,8,0) ∨ k = (113,2944,0,0) ∨ k = (113,2956,0,0) ∨ k = (113,2965,0,0) ∨ k = (113,2965,1,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0113.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P113L2894S3O0.box = b := Option.some.inj (sourceP113L2894S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0027.rowP113L2894S3O0 p w inside
  · subst k
    have same : P113L2894S4O0.box = b := Option.some.inj (sourceP113L2894S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0027.rowP113L2894S4O0 p w inside
  · subst k
    have same : P113L2905S1O0.box = b := Option.some.inj (sourceP113L2905S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0027.rowP113L2905S1O0 p w inside
  · subst k
    have same : P113L2905S2O0.box = b := Option.some.inj (sourceP113L2905S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0027.rowP113L2905S2O0 p w inside
  · subst k
    have same : P113L2905S3O0.box = b := Option.some.inj (sourceP113L2905S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0027.rowP113L2905S3O0 p w inside
  · subst k
    have same : P113L2916S0O0.box = b := Option.some.inj (sourceP113L2916S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0027.rowP113L2916S0O0 p w inside
  · subst k
    have same : P113L2916S2O0.box = b := Option.some.inj (sourceP113L2916S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0027.rowP113L2916S2O0 p w inside
  · subst k
    have same : P113L2916S3O0.box = b := Option.some.inj (sourceP113L2916S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0027.rowP113L2916S3O0 p w inside
  · subst k
    have same : P113L2934S0O0.box = b := Option.some.inj (sourceP113L2934S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0027.rowP113L2934S0O0 p w inside
  · subst k
    have same : P113L2940S2O0.box = b := Option.some.inj (sourceP113L2940S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0027.rowP113L2940S2O0 p w inside
  · subst k
    have same : P113L2940S7O0.box = b := Option.some.inj (sourceP113L2940S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0027.rowP113L2940S7O0 p w inside
  · subst k
    have same : P113L2940S8O0.box = b := Option.some.inj (sourceP113L2940S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0027.rowP113L2940S8O0 p w inside
  · subst k
    have same : P113L2944S0O0.box = b := Option.some.inj (sourceP113L2944S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0027.rowP113L2944S0O0 p w inside
  · subst k
    have same : P113L2956S0O0.box = b := Option.some.inj (sourceP113L2956S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0027.rowP113L2956S0O0 p w inside
  · subst k
    have same : P113L2965S0O0.box = b := Option.some.inj (sourceP113L2965S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0027.rowP113L2965S0O0 p w inside
  · subst k
    have same : P113L2965S1O0.box = b := Option.some.inj (sourceP113L2965S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0027.rowP113L2965S1O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0113Block0027
