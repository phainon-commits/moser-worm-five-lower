import Cloud.Route.Crop.AppliedLinksPart0783Block0045
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0783Block0045
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((783,5626,5,0),P783L5626S5O0.box),((783,5634,0,0),P783L5634S0O0.box),((783,5634,1,0),P783L5634S1O0.box),((783,5634,2,0),P783L5634S2O0.box),((783,5634,3,0),P783L5634S3O0.box),((783,5634,6,0),P783L5634S6O0.box),((783,5634,7,0),P783L5634S7O0.box),((783,5657,0,0),P783L5657S0O0.box),((783,5657,2,0),P783L5657S2O0.box),((783,5657,3,0),P783L5657S3O0.box),((783,5664,1,0),P783L5664S1O0.box),((783,5794,0,0),P783L5794S0O0.box),((783,5794,1,0),P783L5794S1O0.box),((783,5794,2,0),P783L5794S2O0.box),((783,5794,3,0),P783L5794S3O0.box),((783,5794,4,0),P783L5794S4O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP783L5626S5O0 : source (783,5626,5,0) = some P783L5626S5O0.box := by decide +kernel
theorem sourceP783L5634S0O0 : source (783,5634,0,0) = some P783L5634S0O0.box := by decide +kernel
theorem sourceP783L5634S1O0 : source (783,5634,1,0) = some P783L5634S1O0.box := by decide +kernel
theorem sourceP783L5634S2O0 : source (783,5634,2,0) = some P783L5634S2O0.box := by decide +kernel
theorem sourceP783L5634S3O0 : source (783,5634,3,0) = some P783L5634S3O0.box := by decide +kernel
theorem sourceP783L5634S6O0 : source (783,5634,6,0) = some P783L5634S6O0.box := by decide +kernel
theorem sourceP783L5634S7O0 : source (783,5634,7,0) = some P783L5634S7O0.box := by decide +kernel
theorem sourceP783L5657S0O0 : source (783,5657,0,0) = some P783L5657S0O0.box := by decide +kernel
theorem sourceP783L5657S2O0 : source (783,5657,2,0) = some P783L5657S2O0.box := by decide +kernel
theorem sourceP783L5657S3O0 : source (783,5657,3,0) = some P783L5657S3O0.box := by decide +kernel
theorem sourceP783L5664S1O0 : source (783,5664,1,0) = some P783L5664S1O0.box := by decide +kernel
theorem sourceP783L5794S0O0 : source (783,5794,0,0) = some P783L5794S0O0.box := by decide +kernel
theorem sourceP783L5794S1O0 : source (783,5794,1,0) = some P783L5794S1O0.box := by decide +kernel
theorem sourceP783L5794S2O0 : source (783,5794,2,0) = some P783L5794S2O0.box := by decide +kernel
theorem sourceP783L5794S3O0 : source (783,5794,3,0) = some P783L5794S3O0.box := by decide +kernel
theorem sourceP783L5794S4O0 : source (783,5794,4,0) = some P783L5794S4O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (783,5626,5,0) ∨ k = (783,5634,0,0) ∨ k = (783,5634,1,0) ∨ k = (783,5634,2,0) ∨ k = (783,5634,3,0) ∨ k = (783,5634,6,0) ∨ k = (783,5634,7,0) ∨ k = (783,5657,0,0) ∨ k = (783,5657,2,0) ∨ k = (783,5657,3,0) ∨ k = (783,5664,1,0) ∨ k = (783,5794,0,0) ∨ k = (783,5794,1,0) ∨ k = (783,5794,2,0) ∨ k = (783,5794,3,0) ∨ k = (783,5794,4,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0783.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P783L5626S5O0.box = b := Option.some.inj (sourceP783L5626S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0045.rowP783L5626S5O0 p w inside
  · subst k
    have same : P783L5634S0O0.box = b := Option.some.inj (sourceP783L5634S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0045.rowP783L5634S0O0 p w inside
  · subst k
    have same : P783L5634S1O0.box = b := Option.some.inj (sourceP783L5634S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0045.rowP783L5634S1O0 p w inside
  · subst k
    have same : P783L5634S2O0.box = b := Option.some.inj (sourceP783L5634S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0045.rowP783L5634S2O0 p w inside
  · subst k
    have same : P783L5634S3O0.box = b := Option.some.inj (sourceP783L5634S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0045.rowP783L5634S3O0 p w inside
  · subst k
    have same : P783L5634S6O0.box = b := Option.some.inj (sourceP783L5634S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0045.rowP783L5634S6O0 p w inside
  · subst k
    have same : P783L5634S7O0.box = b := Option.some.inj (sourceP783L5634S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0045.rowP783L5634S7O0 p w inside
  · subst k
    have same : P783L5657S0O0.box = b := Option.some.inj (sourceP783L5657S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0045.rowP783L5657S0O0 p w inside
  · subst k
    have same : P783L5657S2O0.box = b := Option.some.inj (sourceP783L5657S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0045.rowP783L5657S2O0 p w inside
  · subst k
    have same : P783L5657S3O0.box = b := Option.some.inj (sourceP783L5657S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0045.rowP783L5657S3O0 p w inside
  · subst k
    have same : P783L5664S1O0.box = b := Option.some.inj (sourceP783L5664S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0045.rowP783L5664S1O0 p w inside
  · subst k
    have same : P783L5794S0O0.box = b := Option.some.inj (sourceP783L5794S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0045.rowP783L5794S0O0 p w inside
  · subst k
    have same : P783L5794S1O0.box = b := Option.some.inj (sourceP783L5794S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0045.rowP783L5794S1O0 p w inside
  · subst k
    have same : P783L5794S2O0.box = b := Option.some.inj (sourceP783L5794S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0045.rowP783L5794S2O0 p w inside
  · subst k
    have same : P783L5794S3O0.box = b := Option.some.inj (sourceP783L5794S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0045.rowP783L5794S3O0 p w inside
  · subst k
    have same : P783L5794S4O0.box = b := Option.some.inj (sourceP783L5794S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0045.rowP783L5794S4O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0783Block0045
