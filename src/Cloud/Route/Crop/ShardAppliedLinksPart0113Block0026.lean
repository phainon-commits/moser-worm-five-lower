import Cloud.Route.Crop.AppliedLinksPart0113Block0026
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0113Block0026
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((113,2818,0,0),P113L2818S0O0.box),((113,2818,1,0),P113L2818S1O0.box),((113,2818,3,0),P113L2818S3O0.box),((113,2818,4,0),P113L2818S4O0.box),((113,2819,0,0),P113L2819S0O0.box),((113,2819,1,0),P113L2819S1O0.box),((113,2819,3,0),P113L2819S3O0.box),((113,2819,4,0),P113L2819S4O0.box),((113,2823,1,0),P113L2823S1O0.box),((113,2858,0,0),P113L2858S0O0.box),((113,2858,1,0),P113L2858S1O0.box),((113,2862,0,0),P113L2862S0O0.box),((113,2862,1,0),P113L2862S1O0.box),((113,2894,0,0),P113L2894S0O0.box),((113,2894,1,0),P113L2894S1O0.box),((113,2894,2,0),P113L2894S2O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP113L2818S0O0 : source (113,2818,0,0) = some P113L2818S0O0.box := by decide +kernel
theorem sourceP113L2818S1O0 : source (113,2818,1,0) = some P113L2818S1O0.box := by decide +kernel
theorem sourceP113L2818S3O0 : source (113,2818,3,0) = some P113L2818S3O0.box := by decide +kernel
theorem sourceP113L2818S4O0 : source (113,2818,4,0) = some P113L2818S4O0.box := by decide +kernel
theorem sourceP113L2819S0O0 : source (113,2819,0,0) = some P113L2819S0O0.box := by decide +kernel
theorem sourceP113L2819S1O0 : source (113,2819,1,0) = some P113L2819S1O0.box := by decide +kernel
theorem sourceP113L2819S3O0 : source (113,2819,3,0) = some P113L2819S3O0.box := by decide +kernel
theorem sourceP113L2819S4O0 : source (113,2819,4,0) = some P113L2819S4O0.box := by decide +kernel
theorem sourceP113L2823S1O0 : source (113,2823,1,0) = some P113L2823S1O0.box := by decide +kernel
theorem sourceP113L2858S0O0 : source (113,2858,0,0) = some P113L2858S0O0.box := by decide +kernel
theorem sourceP113L2858S1O0 : source (113,2858,1,0) = some P113L2858S1O0.box := by decide +kernel
theorem sourceP113L2862S0O0 : source (113,2862,0,0) = some P113L2862S0O0.box := by decide +kernel
theorem sourceP113L2862S1O0 : source (113,2862,1,0) = some P113L2862S1O0.box := by decide +kernel
theorem sourceP113L2894S0O0 : source (113,2894,0,0) = some P113L2894S0O0.box := by decide +kernel
theorem sourceP113L2894S1O0 : source (113,2894,1,0) = some P113L2894S1O0.box := by decide +kernel
theorem sourceP113L2894S2O0 : source (113,2894,2,0) = some P113L2894S2O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (113,2818,0,0) ∨ k = (113,2818,1,0) ∨ k = (113,2818,3,0) ∨ k = (113,2818,4,0) ∨ k = (113,2819,0,0) ∨ k = (113,2819,1,0) ∨ k = (113,2819,3,0) ∨ k = (113,2819,4,0) ∨ k = (113,2823,1,0) ∨ k = (113,2858,0,0) ∨ k = (113,2858,1,0) ∨ k = (113,2862,0,0) ∨ k = (113,2862,1,0) ∨ k = (113,2894,0,0) ∨ k = (113,2894,1,0) ∨ k = (113,2894,2,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0113.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P113L2818S0O0.box = b := Option.some.inj (sourceP113L2818S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0026.rowP113L2818S0O0 p w inside
  · subst k
    have same : P113L2818S1O0.box = b := Option.some.inj (sourceP113L2818S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0026.rowP113L2818S1O0 p w inside
  · subst k
    have same : P113L2818S3O0.box = b := Option.some.inj (sourceP113L2818S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0026.rowP113L2818S3O0 p w inside
  · subst k
    have same : P113L2818S4O0.box = b := Option.some.inj (sourceP113L2818S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0026.rowP113L2818S4O0 p w inside
  · subst k
    have same : P113L2819S0O0.box = b := Option.some.inj (sourceP113L2819S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0026.rowP113L2819S0O0 p w inside
  · subst k
    have same : P113L2819S1O0.box = b := Option.some.inj (sourceP113L2819S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0026.rowP113L2819S1O0 p w inside
  · subst k
    have same : P113L2819S3O0.box = b := Option.some.inj (sourceP113L2819S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0026.rowP113L2819S3O0 p w inside
  · subst k
    have same : P113L2819S4O0.box = b := Option.some.inj (sourceP113L2819S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0026.rowP113L2819S4O0 p w inside
  · subst k
    have same : P113L2823S1O0.box = b := Option.some.inj (sourceP113L2823S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0026.rowP113L2823S1O0 p w inside
  · subst k
    have same : P113L2858S0O0.box = b := Option.some.inj (sourceP113L2858S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0026.rowP113L2858S0O0 p w inside
  · subst k
    have same : P113L2858S1O0.box = b := Option.some.inj (sourceP113L2858S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0026.rowP113L2858S1O0 p w inside
  · subst k
    have same : P113L2862S0O0.box = b := Option.some.inj (sourceP113L2862S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0026.rowP113L2862S0O0 p w inside
  · subst k
    have same : P113L2862S1O0.box = b := Option.some.inj (sourceP113L2862S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0026.rowP113L2862S1O0 p w inside
  · subst k
    have same : P113L2894S0O0.box = b := Option.some.inj (sourceP113L2894S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0026.rowP113L2894S0O0 p w inside
  · subst k
    have same : P113L2894S1O0.box = b := Option.some.inj (sourceP113L2894S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0026.rowP113L2894S1O0 p w inside
  · subst k
    have same : P113L2894S2O0.box = b := Option.some.inj (sourceP113L2894S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0113Block0026.rowP113L2894S2O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0113Block0026
