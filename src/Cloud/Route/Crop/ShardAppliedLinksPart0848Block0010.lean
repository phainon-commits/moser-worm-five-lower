import Cloud.Route.Crop.AppliedLinksPart0848Block0010
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0848Block0010
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((848,3161,8,0),P848L3161S8O0.box),((848,3177,0,0),P848L3177S0O0.box),((848,3177,1,0),P848L3177S1O0.box),((848,3216,4,0),P848L3216S4O0.box),((848,3266,4,0),P848L3266S4O0.box),((848,3267,6,0),P848L3267S6O0.box),((848,3267,7,0),P848L3267S7O0.box),((848,3316,6,0),P848L3316S6O0.box),((848,3348,0,0),P848L3348S0O0.box),((848,3368,3,0),P848L3368S3O0.box),((848,3545,1,0),P848L3545S1O0.box),((848,3559,3,0),P848L3559S3O0.box),((848,3573,0,0),P848L3573S0O0.box),((848,3573,1,0),P848L3573S1O0.box),((848,3626,0,0),P848L3626S0O0.box),((848,3639,0,0),P848L3639S0O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP848L3161S8O0 : source (848,3161,8,0) = some P848L3161S8O0.box := by decide +kernel
theorem sourceP848L3177S0O0 : source (848,3177,0,0) = some P848L3177S0O0.box := by decide +kernel
theorem sourceP848L3177S1O0 : source (848,3177,1,0) = some P848L3177S1O0.box := by decide +kernel
theorem sourceP848L3216S4O0 : source (848,3216,4,0) = some P848L3216S4O0.box := by decide +kernel
theorem sourceP848L3266S4O0 : source (848,3266,4,0) = some P848L3266S4O0.box := by decide +kernel
theorem sourceP848L3267S6O0 : source (848,3267,6,0) = some P848L3267S6O0.box := by decide +kernel
theorem sourceP848L3267S7O0 : source (848,3267,7,0) = some P848L3267S7O0.box := by decide +kernel
theorem sourceP848L3316S6O0 : source (848,3316,6,0) = some P848L3316S6O0.box := by decide +kernel
theorem sourceP848L3348S0O0 : source (848,3348,0,0) = some P848L3348S0O0.box := by decide +kernel
theorem sourceP848L3368S3O0 : source (848,3368,3,0) = some P848L3368S3O0.box := by decide +kernel
theorem sourceP848L3545S1O0 : source (848,3545,1,0) = some P848L3545S1O0.box := by decide +kernel
theorem sourceP848L3559S3O0 : source (848,3559,3,0) = some P848L3559S3O0.box := by decide +kernel
theorem sourceP848L3573S0O0 : source (848,3573,0,0) = some P848L3573S0O0.box := by decide +kernel
theorem sourceP848L3573S1O0 : source (848,3573,1,0) = some P848L3573S1O0.box := by decide +kernel
theorem sourceP848L3626S0O0 : source (848,3626,0,0) = some P848L3626S0O0.box := by decide +kernel
theorem sourceP848L3639S0O0 : source (848,3639,0,0) = some P848L3639S0O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (848,3161,8,0) ∨ k = (848,3177,0,0) ∨ k = (848,3177,1,0) ∨ k = (848,3216,4,0) ∨ k = (848,3266,4,0) ∨ k = (848,3267,6,0) ∨ k = (848,3267,7,0) ∨ k = (848,3316,6,0) ∨ k = (848,3348,0,0) ∨ k = (848,3368,3,0) ∨ k = (848,3545,1,0) ∨ k = (848,3559,3,0) ∨ k = (848,3573,0,0) ∨ k = (848,3573,1,0) ∨ k = (848,3626,0,0) ∨ k = (848,3639,0,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0848.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P848L3161S8O0.box = b := Option.some.inj (sourceP848L3161S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0010.rowP848L3161S8O0 p w inside
  · subst k
    have same : P848L3177S0O0.box = b := Option.some.inj (sourceP848L3177S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0010.rowP848L3177S0O0 p w inside
  · subst k
    have same : P848L3177S1O0.box = b := Option.some.inj (sourceP848L3177S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0010.rowP848L3177S1O0 p w inside
  · subst k
    have same : P848L3216S4O0.box = b := Option.some.inj (sourceP848L3216S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0010.rowP848L3216S4O0 p w inside
  · subst k
    have same : P848L3266S4O0.box = b := Option.some.inj (sourceP848L3266S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0010.rowP848L3266S4O0 p w inside
  · subst k
    have same : P848L3267S6O0.box = b := Option.some.inj (sourceP848L3267S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0010.rowP848L3267S6O0 p w inside
  · subst k
    have same : P848L3267S7O0.box = b := Option.some.inj (sourceP848L3267S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0010.rowP848L3267S7O0 p w inside
  · subst k
    have same : P848L3316S6O0.box = b := Option.some.inj (sourceP848L3316S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0010.rowP848L3316S6O0 p w inside
  · subst k
    have same : P848L3348S0O0.box = b := Option.some.inj (sourceP848L3348S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0010.rowP848L3348S0O0 p w inside
  · subst k
    have same : P848L3368S3O0.box = b := Option.some.inj (sourceP848L3368S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0010.rowP848L3368S3O0 p w inside
  · subst k
    have same : P848L3545S1O0.box = b := Option.some.inj (sourceP848L3545S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0010.rowP848L3545S1O0 p w inside
  · subst k
    have same : P848L3559S3O0.box = b := Option.some.inj (sourceP848L3559S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0010.rowP848L3559S3O0 p w inside
  · subst k
    have same : P848L3573S0O0.box = b := Option.some.inj (sourceP848L3573S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0010.rowP848L3573S0O0 p w inside
  · subst k
    have same : P848L3573S1O0.box = b := Option.some.inj (sourceP848L3573S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0010.rowP848L3573S1O0 p w inside
  · subst k
    have same : P848L3626S0O0.box = b := Option.some.inj (sourceP848L3626S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0010.rowP848L3626S0O0 p w inside
  · subst k
    have same : P848L3639S0O0.box = b := Option.some.inj (sourceP848L3639S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0848Block0010.rowP848L3639S0O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0848Block0010
