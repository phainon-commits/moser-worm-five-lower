import Cloud.Route.Crop.AppliedLinksPart0783Block0044
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0783Block0044
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((783,5265,13,0),P783L5265S13O0.box),((783,5303,0,0),P783L5303S0O0.box),((783,5304,0,0),P783L5304S0O0.box),((783,5371,0,0),P783L5371S0O0.box),((783,5371,1,0),P783L5371S1O0.box),((783,5371,2,0),P783L5371S2O0.box),((783,5371,3,0),P783L5371S3O0.box),((783,5371,4,0),P783L5371S4O0.box),((783,5371,5,0),P783L5371S5O0.box),((783,5371,8,0),P783L5371S8O0.box),((783,5371,11,0),P783L5371S11O0.box),((783,5615,0,0),P783L5615S0O0.box),((783,5615,2,0),P783L5615S2O0.box),((783,5615,3,0),P783L5615S3O0.box),((783,5615,4,0),P783L5615S4O0.box),((783,5626,0,0),P783L5626S0O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP783L5265S13O0 : source (783,5265,13,0) = some P783L5265S13O0.box := by decide +kernel
theorem sourceP783L5303S0O0 : source (783,5303,0,0) = some P783L5303S0O0.box := by decide +kernel
theorem sourceP783L5304S0O0 : source (783,5304,0,0) = some P783L5304S0O0.box := by decide +kernel
theorem sourceP783L5371S0O0 : source (783,5371,0,0) = some P783L5371S0O0.box := by decide +kernel
theorem sourceP783L5371S1O0 : source (783,5371,1,0) = some P783L5371S1O0.box := by decide +kernel
theorem sourceP783L5371S2O0 : source (783,5371,2,0) = some P783L5371S2O0.box := by decide +kernel
theorem sourceP783L5371S3O0 : source (783,5371,3,0) = some P783L5371S3O0.box := by decide +kernel
theorem sourceP783L5371S4O0 : source (783,5371,4,0) = some P783L5371S4O0.box := by decide +kernel
theorem sourceP783L5371S5O0 : source (783,5371,5,0) = some P783L5371S5O0.box := by decide +kernel
theorem sourceP783L5371S8O0 : source (783,5371,8,0) = some P783L5371S8O0.box := by decide +kernel
theorem sourceP783L5371S11O0 : source (783,5371,11,0) = some P783L5371S11O0.box := by decide +kernel
theorem sourceP783L5615S0O0 : source (783,5615,0,0) = some P783L5615S0O0.box := by decide +kernel
theorem sourceP783L5615S2O0 : source (783,5615,2,0) = some P783L5615S2O0.box := by decide +kernel
theorem sourceP783L5615S3O0 : source (783,5615,3,0) = some P783L5615S3O0.box := by decide +kernel
theorem sourceP783L5615S4O0 : source (783,5615,4,0) = some P783L5615S4O0.box := by decide +kernel
theorem sourceP783L5626S0O0 : source (783,5626,0,0) = some P783L5626S0O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (783,5265,13,0) ∨ k = (783,5303,0,0) ∨ k = (783,5304,0,0) ∨ k = (783,5371,0,0) ∨ k = (783,5371,1,0) ∨ k = (783,5371,2,0) ∨ k = (783,5371,3,0) ∨ k = (783,5371,4,0) ∨ k = (783,5371,5,0) ∨ k = (783,5371,8,0) ∨ k = (783,5371,11,0) ∨ k = (783,5615,0,0) ∨ k = (783,5615,2,0) ∨ k = (783,5615,3,0) ∨ k = (783,5615,4,0) ∨ k = (783,5626,0,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0783.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P783L5265S13O0.box = b := Option.some.inj (sourceP783L5265S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0044.rowP783L5265S13O0 p w inside
  · subst k
    have same : P783L5303S0O0.box = b := Option.some.inj (sourceP783L5303S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0044.rowP783L5303S0O0 p w inside
  · subst k
    have same : P783L5304S0O0.box = b := Option.some.inj (sourceP783L5304S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0044.rowP783L5304S0O0 p w inside
  · subst k
    have same : P783L5371S0O0.box = b := Option.some.inj (sourceP783L5371S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0044.rowP783L5371S0O0 p w inside
  · subst k
    have same : P783L5371S1O0.box = b := Option.some.inj (sourceP783L5371S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0044.rowP783L5371S1O0 p w inside
  · subst k
    have same : P783L5371S2O0.box = b := Option.some.inj (sourceP783L5371S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0044.rowP783L5371S2O0 p w inside
  · subst k
    have same : P783L5371S3O0.box = b := Option.some.inj (sourceP783L5371S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0044.rowP783L5371S3O0 p w inside
  · subst k
    have same : P783L5371S4O0.box = b := Option.some.inj (sourceP783L5371S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0044.rowP783L5371S4O0 p w inside
  · subst k
    have same : P783L5371S5O0.box = b := Option.some.inj (sourceP783L5371S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0044.rowP783L5371S5O0 p w inside
  · subst k
    have same : P783L5371S8O0.box = b := Option.some.inj (sourceP783L5371S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0044.rowP783L5371S8O0 p w inside
  · subst k
    have same : P783L5371S11O0.box = b := Option.some.inj (sourceP783L5371S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0044.rowP783L5371S11O0 p w inside
  · subst k
    have same : P783L5615S0O0.box = b := Option.some.inj (sourceP783L5615S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0044.rowP783L5615S0O0 p w inside
  · subst k
    have same : P783L5615S2O0.box = b := Option.some.inj (sourceP783L5615S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0044.rowP783L5615S2O0 p w inside
  · subst k
    have same : P783L5615S3O0.box = b := Option.some.inj (sourceP783L5615S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0044.rowP783L5615S3O0 p w inside
  · subst k
    have same : P783L5615S4O0.box = b := Option.some.inj (sourceP783L5615S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0044.rowP783L5615S4O0 p w inside
  · subst k
    have same : P783L5626S0O0.box = b := Option.some.inj (sourceP783L5626S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0783Block0044.rowP783L5626S0O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0783Block0044
