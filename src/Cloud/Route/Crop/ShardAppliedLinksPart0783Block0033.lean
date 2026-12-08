import Cloud.Route.Crop.AppliedLinksPart0783Block0033
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0783Block0033
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((783,3795,3,0),P783L3795S3O0.box),((783,3806,1,0),P783L3806S1O0.box),((783,3806,3,0),P783L3806S3O0.box),((783,3806,12,0),P783L3806S12O0.box),((783,3861,1,0),P783L3861S1O0.box),((783,3861,3,0),P783L3861S3O0.box),((783,3869,0,0),P783L3869S0O0.box),((783,3869,3,0),P783L3869S3O0.box),((783,3869,4,0),P783L3869S4O0.box),((783,3869,5,0),P783L3869S5O0.box),((783,3869,7,0),P783L3869S7O0.box),((783,3883,0,0),P783L3883S0O0.box),((783,3883,1,0),P783L3883S1O0.box),((783,3883,2,0),P783L3883S2O0.box),((783,3883,3,0),P783L3883S3O0.box),((783,3883,4,0),P783L3883S4O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP783L3795S3O0 : source (783,3795,3,0) = some P783L3795S3O0.box := by decide +kernel
theorem sourceP783L3806S1O0 : source (783,3806,1,0) = some P783L3806S1O0.box := by decide +kernel
theorem sourceP783L3806S3O0 : source (783,3806,3,0) = some P783L3806S3O0.box := by decide +kernel
theorem sourceP783L3806S12O0 : source (783,3806,12,0) = some P783L3806S12O0.box := by decide +kernel
theorem sourceP783L3861S1O0 : source (783,3861,1,0) = some P783L3861S1O0.box := by decide +kernel
theorem sourceP783L3861S3O0 : source (783,3861,3,0) = some P783L3861S3O0.box := by decide +kernel
theorem sourceP783L3869S0O0 : source (783,3869,0,0) = some P783L3869S0O0.box := by decide +kernel
theorem sourceP783L3869S3O0 : source (783,3869,3,0) = some P783L3869S3O0.box := by decide +kernel
theorem sourceP783L3869S4O0 : source (783,3869,4,0) = some P783L3869S4O0.box := by decide +kernel
theorem sourceP783L3869S5O0 : source (783,3869,5,0) = some P783L3869S5O0.box := by decide +kernel
theorem sourceP783L3869S7O0 : source (783,3869,7,0) = some P783L3869S7O0.box := by decide +kernel
theorem sourceP783L3883S0O0 : source (783,3883,0,0) = some P783L3883S0O0.box := by decide +kernel
theorem sourceP783L3883S1O0 : source (783,3883,1,0) = some P783L3883S1O0.box := by decide +kernel
theorem sourceP783L3883S2O0 : source (783,3883,2,0) = some P783L3883S2O0.box := by decide +kernel
theorem sourceP783L3883S3O0 : source (783,3883,3,0) = some P783L3883S3O0.box := by decide +kernel
theorem sourceP783L3883S4O0 : source (783,3883,4,0) = some P783L3883S4O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (783,3795,3,0) ∨ k = (783,3806,1,0) ∨ k = (783,3806,3,0) ∨ k = (783,3806,12,0) ∨ k = (783,3861,1,0) ∨ k = (783,3861,3,0) ∨ k = (783,3869,0,0) ∨ k = (783,3869,3,0) ∨ k = (783,3869,4,0) ∨ k = (783,3869,5,0) ∨ k = (783,3869,7,0) ∨ k = (783,3883,0,0) ∨ k = (783,3883,1,0) ∨ k = (783,3883,2,0) ∨ k = (783,3883,3,0) ∨ k = (783,3883,4,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0783.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P783L3795S3O0.box = b := Option.some.inj (sourceP783L3795S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0033.rowP783L3795S3O0 p w inside
  · subst k
    have same : P783L3806S1O0.box = b := Option.some.inj (sourceP783L3806S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0033.rowP783L3806S1O0 p w inside
  · subst k
    have same : P783L3806S3O0.box = b := Option.some.inj (sourceP783L3806S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0033.rowP783L3806S3O0 p w inside
  · subst k
    have same : P783L3806S12O0.box = b := Option.some.inj (sourceP783L3806S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0033.rowP783L3806S12O0 p w inside
  · subst k
    have same : P783L3861S1O0.box = b := Option.some.inj (sourceP783L3861S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0033.rowP783L3861S1O0 p w inside
  · subst k
    have same : P783L3861S3O0.box = b := Option.some.inj (sourceP783L3861S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0033.rowP783L3861S3O0 p w inside
  · subst k
    have same : P783L3869S0O0.box = b := Option.some.inj (sourceP783L3869S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0033.rowP783L3869S0O0 p w inside
  · subst k
    have same : P783L3869S3O0.box = b := Option.some.inj (sourceP783L3869S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0033.rowP783L3869S3O0 p w inside
  · subst k
    have same : P783L3869S4O0.box = b := Option.some.inj (sourceP783L3869S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0033.rowP783L3869S4O0 p w inside
  · subst k
    have same : P783L3869S5O0.box = b := Option.some.inj (sourceP783L3869S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0033.rowP783L3869S5O0 p w inside
  · subst k
    have same : P783L3869S7O0.box = b := Option.some.inj (sourceP783L3869S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0033.rowP783L3869S7O0 p w inside
  · subst k
    have same : P783L3883S0O0.box = b := Option.some.inj (sourceP783L3883S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0033.rowP783L3883S0O0 p w inside
  · subst k
    have same : P783L3883S1O0.box = b := Option.some.inj (sourceP783L3883S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0033.rowP783L3883S1O0 p w inside
  · subst k
    have same : P783L3883S2O0.box = b := Option.some.inj (sourceP783L3883S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0033.rowP783L3883S2O0 p w inside
  · subst k
    have same : P783L3883S3O0.box = b := Option.some.inj (sourceP783L3883S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0033.rowP783L3883S3O0 p w inside
  · subst k
    have same : P783L3883S4O0.box = b := Option.some.inj (sourceP783L3883S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0033.rowP783L3883S4O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0783Block0033
