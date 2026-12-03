import Cloud.Route.Crop.AppliedLinksPart0882Block0003
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0882Block0003
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((882,3088,1,0),P882L3088S1O0.box),((882,3469,0,0),P882L3469S0O0.box),((882,3469,1,0),P882L3469S1O0.box),((882,3724,0,0),P882L3724S0O0.box),((882,3724,2,0),P882L3724S2O0.box),((882,3724,3,0),P882L3724S3O0.box),((882,3891,0,0),P882L3891S0O0.box),((882,3891,1,0),P882L3891S1O0.box),((882,3891,2,0),P882L3891S2O0.box),((882,3913,1,0),P882L3913S1O0.box),((882,3913,2,0),P882L3913S2O0.box),((882,3913,3,0),P882L3913S3O0.box),((882,3913,4,0),P882L3913S4O0.box),((882,3913,5,0),P882L3913S5O0.box),((882,3974,2,0),P882L3974S2O0.box),((882,3974,3,0),P882L3974S3O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP882L3088S1O0 : source (882,3088,1,0) = some P882L3088S1O0.box := by decide +kernel
theorem sourceP882L3469S0O0 : source (882,3469,0,0) = some P882L3469S0O0.box := by decide +kernel
theorem sourceP882L3469S1O0 : source (882,3469,1,0) = some P882L3469S1O0.box := by decide +kernel
theorem sourceP882L3724S0O0 : source (882,3724,0,0) = some P882L3724S0O0.box := by decide +kernel
theorem sourceP882L3724S2O0 : source (882,3724,2,0) = some P882L3724S2O0.box := by decide +kernel
theorem sourceP882L3724S3O0 : source (882,3724,3,0) = some P882L3724S3O0.box := by decide +kernel
theorem sourceP882L3891S0O0 : source (882,3891,0,0) = some P882L3891S0O0.box := by decide +kernel
theorem sourceP882L3891S1O0 : source (882,3891,1,0) = some P882L3891S1O0.box := by decide +kernel
theorem sourceP882L3891S2O0 : source (882,3891,2,0) = some P882L3891S2O0.box := by decide +kernel
theorem sourceP882L3913S1O0 : source (882,3913,1,0) = some P882L3913S1O0.box := by decide +kernel
theorem sourceP882L3913S2O0 : source (882,3913,2,0) = some P882L3913S2O0.box := by decide +kernel
theorem sourceP882L3913S3O0 : source (882,3913,3,0) = some P882L3913S3O0.box := by decide +kernel
theorem sourceP882L3913S4O0 : source (882,3913,4,0) = some P882L3913S4O0.box := by decide +kernel
theorem sourceP882L3913S5O0 : source (882,3913,5,0) = some P882L3913S5O0.box := by decide +kernel
theorem sourceP882L3974S2O0 : source (882,3974,2,0) = some P882L3974S2O0.box := by decide +kernel
theorem sourceP882L3974S3O0 : source (882,3974,3,0) = some P882L3974S3O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (882,3088,1,0) ∨ k = (882,3469,0,0) ∨ k = (882,3469,1,0) ∨ k = (882,3724,0,0) ∨ k = (882,3724,2,0) ∨ k = (882,3724,3,0) ∨ k = (882,3891,0,0) ∨ k = (882,3891,1,0) ∨ k = (882,3891,2,0) ∨ k = (882,3913,1,0) ∨ k = (882,3913,2,0) ∨ k = (882,3913,3,0) ∨ k = (882,3913,4,0) ∨ k = (882,3913,5,0) ∨ k = (882,3974,2,0) ∨ k = (882,3974,3,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0882.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P882L3088S1O0.box = b := Option.some.inj (sourceP882L3088S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0882Block0003.rowP882L3088S1O0 p w inside
  · subst k
    have same : P882L3469S0O0.box = b := Option.some.inj (sourceP882L3469S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0882Block0003.rowP882L3469S0O0 p w inside
  · subst k
    have same : P882L3469S1O0.box = b := Option.some.inj (sourceP882L3469S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0882Block0003.rowP882L3469S1O0 p w inside
  · subst k
    have same : P882L3724S0O0.box = b := Option.some.inj (sourceP882L3724S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0882Block0003.rowP882L3724S0O0 p w inside
  · subst k
    have same : P882L3724S2O0.box = b := Option.some.inj (sourceP882L3724S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0882Block0003.rowP882L3724S2O0 p w inside
  · subst k
    have same : P882L3724S3O0.box = b := Option.some.inj (sourceP882L3724S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0882Block0003.rowP882L3724S3O0 p w inside
  · subst k
    have same : P882L3891S0O0.box = b := Option.some.inj (sourceP882L3891S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0882Block0003.rowP882L3891S0O0 p w inside
  · subst k
    have same : P882L3891S1O0.box = b := Option.some.inj (sourceP882L3891S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0882Block0003.rowP882L3891S1O0 p w inside
  · subst k
    have same : P882L3891S2O0.box = b := Option.some.inj (sourceP882L3891S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0882Block0003.rowP882L3891S2O0 p w inside
  · subst k
    have same : P882L3913S1O0.box = b := Option.some.inj (sourceP882L3913S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0882Block0003.rowP882L3913S1O0 p w inside
  · subst k
    have same : P882L3913S2O0.box = b := Option.some.inj (sourceP882L3913S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0882Block0003.rowP882L3913S2O0 p w inside
  · subst k
    have same : P882L3913S3O0.box = b := Option.some.inj (sourceP882L3913S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0882Block0003.rowP882L3913S3O0 p w inside
  · subst k
    have same : P882L3913S4O0.box = b := Option.some.inj (sourceP882L3913S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0882Block0003.rowP882L3913S4O0 p w inside
  · subst k
    have same : P882L3913S5O0.box = b := Option.some.inj (sourceP882L3913S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0882Block0003.rowP882L3913S5O0 p w inside
  · subst k
    have same : P882L3974S2O0.box = b := Option.some.inj (sourceP882L3974S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0882Block0003.rowP882L3974S2O0 p w inside
  · subst k
    have same : P882L3974S3O0.box = b := Option.some.inj (sourceP882L3974S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0882Block0003.rowP882L3974S3O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0882Block0003
