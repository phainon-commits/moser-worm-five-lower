import Cloud.Route.Crop.AppliedLinksPart0783Block0030
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0783Block0030
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((783,3284,3,0),P783L3284S3O0.box),((783,3284,4,0),P783L3284S4O0.box),((783,3284,5,0),P783L3284S5O0.box),((783,3284,6,0),P783L3284S6O0.box),((783,3379,0,0),P783L3379S0O0.box),((783,3379,1,0),P783L3379S1O0.box),((783,3481,1,0),P783L3481S1O0.box),((783,3520,1,0),P783L3520S1O0.box),((783,3520,3,0),P783L3520S3O0.box),((783,3573,0,0),P783L3573S0O0.box),((783,3573,1,0),P783L3573S1O0.box),((783,3574,0,0),P783L3574S0O0.box),((783,3574,1,0),P783L3574S1O0.box),((783,3574,4,0),P783L3574S4O0.box),((783,3601,2,0),P783L3601S2O0.box),((783,3601,3,0),P783L3601S3O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP783L3284S3O0 : source (783,3284,3,0) = some P783L3284S3O0.box := by decide +kernel
theorem sourceP783L3284S4O0 : source (783,3284,4,0) = some P783L3284S4O0.box := by decide +kernel
theorem sourceP783L3284S5O0 : source (783,3284,5,0) = some P783L3284S5O0.box := by decide +kernel
theorem sourceP783L3284S6O0 : source (783,3284,6,0) = some P783L3284S6O0.box := by decide +kernel
theorem sourceP783L3379S0O0 : source (783,3379,0,0) = some P783L3379S0O0.box := by decide +kernel
theorem sourceP783L3379S1O0 : source (783,3379,1,0) = some P783L3379S1O0.box := by decide +kernel
theorem sourceP783L3481S1O0 : source (783,3481,1,0) = some P783L3481S1O0.box := by decide +kernel
theorem sourceP783L3520S1O0 : source (783,3520,1,0) = some P783L3520S1O0.box := by decide +kernel
theorem sourceP783L3520S3O0 : source (783,3520,3,0) = some P783L3520S3O0.box := by decide +kernel
theorem sourceP783L3573S0O0 : source (783,3573,0,0) = some P783L3573S0O0.box := by decide +kernel
theorem sourceP783L3573S1O0 : source (783,3573,1,0) = some P783L3573S1O0.box := by decide +kernel
theorem sourceP783L3574S0O0 : source (783,3574,0,0) = some P783L3574S0O0.box := by decide +kernel
theorem sourceP783L3574S1O0 : source (783,3574,1,0) = some P783L3574S1O0.box := by decide +kernel
theorem sourceP783L3574S4O0 : source (783,3574,4,0) = some P783L3574S4O0.box := by decide +kernel
theorem sourceP783L3601S2O0 : source (783,3601,2,0) = some P783L3601S2O0.box := by decide +kernel
theorem sourceP783L3601S3O0 : source (783,3601,3,0) = some P783L3601S3O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (783,3284,3,0) ∨ k = (783,3284,4,0) ∨ k = (783,3284,5,0) ∨ k = (783,3284,6,0) ∨ k = (783,3379,0,0) ∨ k = (783,3379,1,0) ∨ k = (783,3481,1,0) ∨ k = (783,3520,1,0) ∨ k = (783,3520,3,0) ∨ k = (783,3573,0,0) ∨ k = (783,3573,1,0) ∨ k = (783,3574,0,0) ∨ k = (783,3574,1,0) ∨ k = (783,3574,4,0) ∨ k = (783,3601,2,0) ∨ k = (783,3601,3,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0783.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P783L3284S3O0.box = b := Option.some.inj (sourceP783L3284S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0030.rowP783L3284S3O0 p w inside
  · subst k
    have same : P783L3284S4O0.box = b := Option.some.inj (sourceP783L3284S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0030.rowP783L3284S4O0 p w inside
  · subst k
    have same : P783L3284S5O0.box = b := Option.some.inj (sourceP783L3284S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0030.rowP783L3284S5O0 p w inside
  · subst k
    have same : P783L3284S6O0.box = b := Option.some.inj (sourceP783L3284S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0030.rowP783L3284S6O0 p w inside
  · subst k
    have same : P783L3379S0O0.box = b := Option.some.inj (sourceP783L3379S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0030.rowP783L3379S0O0 p w inside
  · subst k
    have same : P783L3379S1O0.box = b := Option.some.inj (sourceP783L3379S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0030.rowP783L3379S1O0 p w inside
  · subst k
    have same : P783L3481S1O0.box = b := Option.some.inj (sourceP783L3481S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0030.rowP783L3481S1O0 p w inside
  · subst k
    have same : P783L3520S1O0.box = b := Option.some.inj (sourceP783L3520S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0030.rowP783L3520S1O0 p w inside
  · subst k
    have same : P783L3520S3O0.box = b := Option.some.inj (sourceP783L3520S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0030.rowP783L3520S3O0 p w inside
  · subst k
    have same : P783L3573S0O0.box = b := Option.some.inj (sourceP783L3573S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0030.rowP783L3573S0O0 p w inside
  · subst k
    have same : P783L3573S1O0.box = b := Option.some.inj (sourceP783L3573S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0030.rowP783L3573S1O0 p w inside
  · subst k
    have same : P783L3574S0O0.box = b := Option.some.inj (sourceP783L3574S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0030.rowP783L3574S0O0 p w inside
  · subst k
    have same : P783L3574S1O0.box = b := Option.some.inj (sourceP783L3574S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0030.rowP783L3574S1O0 p w inside
  · subst k
    have same : P783L3574S4O0.box = b := Option.some.inj (sourceP783L3574S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0030.rowP783L3574S4O0 p w inside
  · subst k
    have same : P783L3601S2O0.box = b := Option.some.inj (sourceP783L3601S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0030.rowP783L3601S2O0 p w inside
  · subst k
    have same : P783L3601S3O0.box = b := Option.some.inj (sourceP783L3601S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0030.rowP783L3601S3O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0783Block0030
