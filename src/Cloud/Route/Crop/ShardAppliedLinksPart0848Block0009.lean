import Cloud.Route.Crop.AppliedLinksPart0848Block0009
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0848Block0009
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((848,2850,9,0),P848L2850S9O0.box),((848,2850,10,0),P848L2850S10O0.box),((848,2898,1,0),P848L2898S1O0.box),((848,2966,0,0),P848L2966S0O0.box),((848,2990,0,0),P848L2990S0O0.box),((848,2990,1,0),P848L2990S1O0.box),((848,3034,3,0),P848L3034S3O0.box),((848,3052,1,0),P848L3052S1O0.box),((848,3052,3,0),P848L3052S3O0.box),((848,3052,4,0),P848L3052S4O0.box),((848,3069,2,0),P848L3069S2O0.box),((848,3096,1,0),P848L3096S1O0.box),((848,3136,5,0),P848L3136S5O0.box),((848,3158,2,0),P848L3158S2O0.box),((848,3158,3,0),P848L3158S3O0.box),((848,3161,7,0),P848L3161S7O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP848L2850S9O0 : source (848,2850,9,0) = some P848L2850S9O0.box := by decide +kernel
theorem sourceP848L2850S10O0 : source (848,2850,10,0) = some P848L2850S10O0.box := by decide +kernel
theorem sourceP848L2898S1O0 : source (848,2898,1,0) = some P848L2898S1O0.box := by decide +kernel
theorem sourceP848L2966S0O0 : source (848,2966,0,0) = some P848L2966S0O0.box := by decide +kernel
theorem sourceP848L2990S0O0 : source (848,2990,0,0) = some P848L2990S0O0.box := by decide +kernel
theorem sourceP848L2990S1O0 : source (848,2990,1,0) = some P848L2990S1O0.box := by decide +kernel
theorem sourceP848L3034S3O0 : source (848,3034,3,0) = some P848L3034S3O0.box := by decide +kernel
theorem sourceP848L3052S1O0 : source (848,3052,1,0) = some P848L3052S1O0.box := by decide +kernel
theorem sourceP848L3052S3O0 : source (848,3052,3,0) = some P848L3052S3O0.box := by decide +kernel
theorem sourceP848L3052S4O0 : source (848,3052,4,0) = some P848L3052S4O0.box := by decide +kernel
theorem sourceP848L3069S2O0 : source (848,3069,2,0) = some P848L3069S2O0.box := by decide +kernel
theorem sourceP848L3096S1O0 : source (848,3096,1,0) = some P848L3096S1O0.box := by decide +kernel
theorem sourceP848L3136S5O0 : source (848,3136,5,0) = some P848L3136S5O0.box := by decide +kernel
theorem sourceP848L3158S2O0 : source (848,3158,2,0) = some P848L3158S2O0.box := by decide +kernel
theorem sourceP848L3158S3O0 : source (848,3158,3,0) = some P848L3158S3O0.box := by decide +kernel
theorem sourceP848L3161S7O0 : source (848,3161,7,0) = some P848L3161S7O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (848,2850,9,0) ∨ k = (848,2850,10,0) ∨ k = (848,2898,1,0) ∨ k = (848,2966,0,0) ∨ k = (848,2990,0,0) ∨ k = (848,2990,1,0) ∨ k = (848,3034,3,0) ∨ k = (848,3052,1,0) ∨ k = (848,3052,3,0) ∨ k = (848,3052,4,0) ∨ k = (848,3069,2,0) ∨ k = (848,3096,1,0) ∨ k = (848,3136,5,0) ∨ k = (848,3158,2,0) ∨ k = (848,3158,3,0) ∨ k = (848,3161,7,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0848.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P848L2850S9O0.box = b := Option.some.inj (sourceP848L2850S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0009.rowP848L2850S9O0 p w inside
  · subst k
    have same : P848L2850S10O0.box = b := Option.some.inj (sourceP848L2850S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0009.rowP848L2850S10O0 p w inside
  · subst k
    have same : P848L2898S1O0.box = b := Option.some.inj (sourceP848L2898S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0009.rowP848L2898S1O0 p w inside
  · subst k
    have same : P848L2966S0O0.box = b := Option.some.inj (sourceP848L2966S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0009.rowP848L2966S0O0 p w inside
  · subst k
    have same : P848L2990S0O0.box = b := Option.some.inj (sourceP848L2990S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0009.rowP848L2990S0O0 p w inside
  · subst k
    have same : P848L2990S1O0.box = b := Option.some.inj (sourceP848L2990S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0009.rowP848L2990S1O0 p w inside
  · subst k
    have same : P848L3034S3O0.box = b := Option.some.inj (sourceP848L3034S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0009.rowP848L3034S3O0 p w inside
  · subst k
    have same : P848L3052S1O0.box = b := Option.some.inj (sourceP848L3052S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0009.rowP848L3052S1O0 p w inside
  · subst k
    have same : P848L3052S3O0.box = b := Option.some.inj (sourceP848L3052S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0009.rowP848L3052S3O0 p w inside
  · subst k
    have same : P848L3052S4O0.box = b := Option.some.inj (sourceP848L3052S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0009.rowP848L3052S4O0 p w inside
  · subst k
    have same : P848L3069S2O0.box = b := Option.some.inj (sourceP848L3069S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0009.rowP848L3069S2O0 p w inside
  · subst k
    have same : P848L3096S1O0.box = b := Option.some.inj (sourceP848L3096S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0009.rowP848L3096S1O0 p w inside
  · subst k
    have same : P848L3136S5O0.box = b := Option.some.inj (sourceP848L3136S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0009.rowP848L3136S5O0 p w inside
  · subst k
    have same : P848L3158S2O0.box = b := Option.some.inj (sourceP848L3158S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0009.rowP848L3158S2O0 p w inside
  · subst k
    have same : P848L3158S3O0.box = b := Option.some.inj (sourceP848L3158S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0009.rowP848L3158S3O0 p w inside
  · subst k
    have same : P848L3161S7O0.box = b := Option.some.inj (sourceP848L3161S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0009.rowP848L3161S7O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0848Block0009
