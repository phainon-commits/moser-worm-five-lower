import Cloud.Route.Crop.AppliedLinksPart0369Block0028
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0369Block0028
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((369,3880,5,0),P369L3880S5O0.box),((369,3880,6,0),P369L3880S6O0.box),((369,3881,0,0),P369L3881S0O0.box),((369,3881,3,0),P369L3881S3O0.box),((369,3881,7,0),P369L3881S7O0.box),((369,3881,8,0),P369L3881S8O0.box),((369,3884,0,0),P369L3884S0O0.box),((369,3917,0,0),P369L3917S0O0.box),((369,3917,1,0),P369L3917S1O0.box),((369,3917,2,0),P369L3917S2O0.box),((369,3917,3,0),P369L3917S3O0.box),((369,3917,4,0),P369L3917S4O0.box),((369,3917,5,0),P369L3917S5O0.box),((369,3917,6,0),P369L3917S6O0.box),((369,3917,7,0),P369L3917S7O0.box),((369,3917,8,0),P369L3917S8O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP369L3880S5O0 : source (369,3880,5,0) = some P369L3880S5O0.box := by decide +kernel
theorem sourceP369L3880S6O0 : source (369,3880,6,0) = some P369L3880S6O0.box := by decide +kernel
theorem sourceP369L3881S0O0 : source (369,3881,0,0) = some P369L3881S0O0.box := by decide +kernel
theorem sourceP369L3881S3O0 : source (369,3881,3,0) = some P369L3881S3O0.box := by decide +kernel
theorem sourceP369L3881S7O0 : source (369,3881,7,0) = some P369L3881S7O0.box := by decide +kernel
theorem sourceP369L3881S8O0 : source (369,3881,8,0) = some P369L3881S8O0.box := by decide +kernel
theorem sourceP369L3884S0O0 : source (369,3884,0,0) = some P369L3884S0O0.box := by decide +kernel
theorem sourceP369L3917S0O0 : source (369,3917,0,0) = some P369L3917S0O0.box := by decide +kernel
theorem sourceP369L3917S1O0 : source (369,3917,1,0) = some P369L3917S1O0.box := by decide +kernel
theorem sourceP369L3917S2O0 : source (369,3917,2,0) = some P369L3917S2O0.box := by decide +kernel
theorem sourceP369L3917S3O0 : source (369,3917,3,0) = some P369L3917S3O0.box := by decide +kernel
theorem sourceP369L3917S4O0 : source (369,3917,4,0) = some P369L3917S4O0.box := by decide +kernel
theorem sourceP369L3917S5O0 : source (369,3917,5,0) = some P369L3917S5O0.box := by decide +kernel
theorem sourceP369L3917S6O0 : source (369,3917,6,0) = some P369L3917S6O0.box := by decide +kernel
theorem sourceP369L3917S7O0 : source (369,3917,7,0) = some P369L3917S7O0.box := by decide +kernel
theorem sourceP369L3917S8O0 : source (369,3917,8,0) = some P369L3917S8O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (369,3880,5,0) ∨ k = (369,3880,6,0) ∨ k = (369,3881,0,0) ∨ k = (369,3881,3,0) ∨ k = (369,3881,7,0) ∨ k = (369,3881,8,0) ∨ k = (369,3884,0,0) ∨ k = (369,3917,0,0) ∨ k = (369,3917,1,0) ∨ k = (369,3917,2,0) ∨ k = (369,3917,3,0) ∨ k = (369,3917,4,0) ∨ k = (369,3917,5,0) ∨ k = (369,3917,6,0) ∨ k = (369,3917,7,0) ∨ k = (369,3917,8,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0369.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P369L3880S5O0.box = b := Option.some.inj (sourceP369L3880S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0028.rowP369L3880S5O0 p w inside
  · subst k
    have same : P369L3880S6O0.box = b := Option.some.inj (sourceP369L3880S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0028.rowP369L3880S6O0 p w inside
  · subst k
    have same : P369L3881S0O0.box = b := Option.some.inj (sourceP369L3881S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0028.rowP369L3881S0O0 p w inside
  · subst k
    have same : P369L3881S3O0.box = b := Option.some.inj (sourceP369L3881S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0028.rowP369L3881S3O0 p w inside
  · subst k
    have same : P369L3881S7O0.box = b := Option.some.inj (sourceP369L3881S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0028.rowP369L3881S7O0 p w inside
  · subst k
    have same : P369L3881S8O0.box = b := Option.some.inj (sourceP369L3881S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0028.rowP369L3881S8O0 p w inside
  · subst k
    have same : P369L3884S0O0.box = b := Option.some.inj (sourceP369L3884S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0028.rowP369L3884S0O0 p w inside
  · subst k
    have same : P369L3917S0O0.box = b := Option.some.inj (sourceP369L3917S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0028.rowP369L3917S0O0 p w inside
  · subst k
    have same : P369L3917S1O0.box = b := Option.some.inj (sourceP369L3917S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0028.rowP369L3917S1O0 p w inside
  · subst k
    have same : P369L3917S2O0.box = b := Option.some.inj (sourceP369L3917S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0028.rowP369L3917S2O0 p w inside
  · subst k
    have same : P369L3917S3O0.box = b := Option.some.inj (sourceP369L3917S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0028.rowP369L3917S3O0 p w inside
  · subst k
    have same : P369L3917S4O0.box = b := Option.some.inj (sourceP369L3917S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0028.rowP369L3917S4O0 p w inside
  · subst k
    have same : P369L3917S5O0.box = b := Option.some.inj (sourceP369L3917S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0028.rowP369L3917S5O0 p w inside
  · subst k
    have same : P369L3917S6O0.box = b := Option.some.inj (sourceP369L3917S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0028.rowP369L3917S6O0 p w inside
  · subst k
    have same : P369L3917S7O0.box = b := Option.some.inj (sourceP369L3917S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0028.rowP369L3917S7O0 p w inside
  · subst k
    have same : P369L3917S8O0.box = b := Option.some.inj (sourceP369L3917S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0028.rowP369L3917S8O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0369Block0028
