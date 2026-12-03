import Cloud.Route.Crop.AppliedLinksPart0369Block0024
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0369Block0024
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((369,3275,4,0),P369L3275S4O0.box),((369,3275,5,0),P369L3275S5O0.box),((369,3307,5,0),P369L3307S5O0.box),((369,3333,1,0),P369L3333S1O0.box),((369,3333,2,0),P369L3333S2O0.box),((369,3333,3,0),P369L3333S3O0.box),((369,3333,4,0),P369L3333S4O0.box),((369,3366,0,0),P369L3366S0O0.box),((369,3366,2,0),P369L3366S2O0.box),((369,3366,3,0),P369L3366S3O0.box),((369,3534,0,0),P369L3534S0O0.box),((369,3534,1,0),P369L3534S1O0.box),((369,3534,2,0),P369L3534S2O0.box),((369,3535,2,0),P369L3535S2O0.box),((369,3535,3,0),P369L3535S3O0.box),((369,3535,4,0),P369L3535S4O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP369L3275S4O0 : source (369,3275,4,0) = some P369L3275S4O0.box := by decide +kernel
theorem sourceP369L3275S5O0 : source (369,3275,5,0) = some P369L3275S5O0.box := by decide +kernel
theorem sourceP369L3307S5O0 : source (369,3307,5,0) = some P369L3307S5O0.box := by decide +kernel
theorem sourceP369L3333S1O0 : source (369,3333,1,0) = some P369L3333S1O0.box := by decide +kernel
theorem sourceP369L3333S2O0 : source (369,3333,2,0) = some P369L3333S2O0.box := by decide +kernel
theorem sourceP369L3333S3O0 : source (369,3333,3,0) = some P369L3333S3O0.box := by decide +kernel
theorem sourceP369L3333S4O0 : source (369,3333,4,0) = some P369L3333S4O0.box := by decide +kernel
theorem sourceP369L3366S0O0 : source (369,3366,0,0) = some P369L3366S0O0.box := by decide +kernel
theorem sourceP369L3366S2O0 : source (369,3366,2,0) = some P369L3366S2O0.box := by decide +kernel
theorem sourceP369L3366S3O0 : source (369,3366,3,0) = some P369L3366S3O0.box := by decide +kernel
theorem sourceP369L3534S0O0 : source (369,3534,0,0) = some P369L3534S0O0.box := by decide +kernel
theorem sourceP369L3534S1O0 : source (369,3534,1,0) = some P369L3534S1O0.box := by decide +kernel
theorem sourceP369L3534S2O0 : source (369,3534,2,0) = some P369L3534S2O0.box := by decide +kernel
theorem sourceP369L3535S2O0 : source (369,3535,2,0) = some P369L3535S2O0.box := by decide +kernel
theorem sourceP369L3535S3O0 : source (369,3535,3,0) = some P369L3535S3O0.box := by decide +kernel
theorem sourceP369L3535S4O0 : source (369,3535,4,0) = some P369L3535S4O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (369,3275,4,0) ∨ k = (369,3275,5,0) ∨ k = (369,3307,5,0) ∨ k = (369,3333,1,0) ∨ k = (369,3333,2,0) ∨ k = (369,3333,3,0) ∨ k = (369,3333,4,0) ∨ k = (369,3366,0,0) ∨ k = (369,3366,2,0) ∨ k = (369,3366,3,0) ∨ k = (369,3534,0,0) ∨ k = (369,3534,1,0) ∨ k = (369,3534,2,0) ∨ k = (369,3535,2,0) ∨ k = (369,3535,3,0) ∨ k = (369,3535,4,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0369.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P369L3275S4O0.box = b := Option.some.inj (sourceP369L3275S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0024.rowP369L3275S4O0 p w inside
  · subst k
    have same : P369L3275S5O0.box = b := Option.some.inj (sourceP369L3275S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0024.rowP369L3275S5O0 p w inside
  · subst k
    have same : P369L3307S5O0.box = b := Option.some.inj (sourceP369L3307S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0024.rowP369L3307S5O0 p w inside
  · subst k
    have same : P369L3333S1O0.box = b := Option.some.inj (sourceP369L3333S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0024.rowP369L3333S1O0 p w inside
  · subst k
    have same : P369L3333S2O0.box = b := Option.some.inj (sourceP369L3333S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0024.rowP369L3333S2O0 p w inside
  · subst k
    have same : P369L3333S3O0.box = b := Option.some.inj (sourceP369L3333S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0024.rowP369L3333S3O0 p w inside
  · subst k
    have same : P369L3333S4O0.box = b := Option.some.inj (sourceP369L3333S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0024.rowP369L3333S4O0 p w inside
  · subst k
    have same : P369L3366S0O0.box = b := Option.some.inj (sourceP369L3366S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0024.rowP369L3366S0O0 p w inside
  · subst k
    have same : P369L3366S2O0.box = b := Option.some.inj (sourceP369L3366S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0024.rowP369L3366S2O0 p w inside
  · subst k
    have same : P369L3366S3O0.box = b := Option.some.inj (sourceP369L3366S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0024.rowP369L3366S3O0 p w inside
  · subst k
    have same : P369L3534S0O0.box = b := Option.some.inj (sourceP369L3534S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0024.rowP369L3534S0O0 p w inside
  · subst k
    have same : P369L3534S1O0.box = b := Option.some.inj (sourceP369L3534S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0024.rowP369L3534S1O0 p w inside
  · subst k
    have same : P369L3534S2O0.box = b := Option.some.inj (sourceP369L3534S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0024.rowP369L3534S2O0 p w inside
  · subst k
    have same : P369L3535S2O0.box = b := Option.some.inj (sourceP369L3535S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0024.rowP369L3535S2O0 p w inside
  · subst k
    have same : P369L3535S3O0.box = b := Option.some.inj (sourceP369L3535S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0024.rowP369L3535S3O0 p w inside
  · subst k
    have same : P369L3535S4O0.box = b := Option.some.inj (sourceP369L3535S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0024.rowP369L3535S4O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0369Block0024
