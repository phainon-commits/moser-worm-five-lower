import Cloud.Route.Crop.AppliedLinksPart0369Block0027
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0369Block0027
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((369,3677,5,0),P369L3677S5O0.box),((369,3677,19,0),P369L3677S19O0.box),((369,3677,20,0),P369L3677S20O0.box),((369,3678,1,0),P369L3678S1O0.box),((369,3678,9,0),P369L3678S9O0.box),((369,3678,10,0),P369L3678S10O0.box),((369,3678,20,0),P369L3678S20O0.box),((369,3678,21,0),P369L3678S21O0.box),((369,3745,0,0),P369L3745S0O0.box),((369,3745,1,0),P369L3745S1O0.box),((369,3766,1,0),P369L3766S1O0.box),((369,3880,0,0),P369L3880S0O0.box),((369,3880,1,0),P369L3880S1O0.box),((369,3880,2,0),P369L3880S2O0.box),((369,3880,3,0),P369L3880S3O0.box),((369,3880,4,0),P369L3880S4O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP369L3677S5O0 : source (369,3677,5,0) = some P369L3677S5O0.box := by decide +kernel
theorem sourceP369L3677S19O0 : source (369,3677,19,0) = some P369L3677S19O0.box := by decide +kernel
theorem sourceP369L3677S20O0 : source (369,3677,20,0) = some P369L3677S20O0.box := by decide +kernel
theorem sourceP369L3678S1O0 : source (369,3678,1,0) = some P369L3678S1O0.box := by decide +kernel
theorem sourceP369L3678S9O0 : source (369,3678,9,0) = some P369L3678S9O0.box := by decide +kernel
theorem sourceP369L3678S10O0 : source (369,3678,10,0) = some P369L3678S10O0.box := by decide +kernel
theorem sourceP369L3678S20O0 : source (369,3678,20,0) = some P369L3678S20O0.box := by decide +kernel
theorem sourceP369L3678S21O0 : source (369,3678,21,0) = some P369L3678S21O0.box := by decide +kernel
theorem sourceP369L3745S0O0 : source (369,3745,0,0) = some P369L3745S0O0.box := by decide +kernel
theorem sourceP369L3745S1O0 : source (369,3745,1,0) = some P369L3745S1O0.box := by decide +kernel
theorem sourceP369L3766S1O0 : source (369,3766,1,0) = some P369L3766S1O0.box := by decide +kernel
theorem sourceP369L3880S0O0 : source (369,3880,0,0) = some P369L3880S0O0.box := by decide +kernel
theorem sourceP369L3880S1O0 : source (369,3880,1,0) = some P369L3880S1O0.box := by decide +kernel
theorem sourceP369L3880S2O0 : source (369,3880,2,0) = some P369L3880S2O0.box := by decide +kernel
theorem sourceP369L3880S3O0 : source (369,3880,3,0) = some P369L3880S3O0.box := by decide +kernel
theorem sourceP369L3880S4O0 : source (369,3880,4,0) = some P369L3880S4O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (369,3677,5,0) ∨ k = (369,3677,19,0) ∨ k = (369,3677,20,0) ∨ k = (369,3678,1,0) ∨ k = (369,3678,9,0) ∨ k = (369,3678,10,0) ∨ k = (369,3678,20,0) ∨ k = (369,3678,21,0) ∨ k = (369,3745,0,0) ∨ k = (369,3745,1,0) ∨ k = (369,3766,1,0) ∨ k = (369,3880,0,0) ∨ k = (369,3880,1,0) ∨ k = (369,3880,2,0) ∨ k = (369,3880,3,0) ∨ k = (369,3880,4,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0369.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P369L3677S5O0.box = b := Option.some.inj (sourceP369L3677S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0027.rowP369L3677S5O0 p w inside
  · subst k
    have same : P369L3677S19O0.box = b := Option.some.inj (sourceP369L3677S19O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0027.rowP369L3677S19O0 p w inside
  · subst k
    have same : P369L3677S20O0.box = b := Option.some.inj (sourceP369L3677S20O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0027.rowP369L3677S20O0 p w inside
  · subst k
    have same : P369L3678S1O0.box = b := Option.some.inj (sourceP369L3678S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0027.rowP369L3678S1O0 p w inside
  · subst k
    have same : P369L3678S9O0.box = b := Option.some.inj (sourceP369L3678S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0027.rowP369L3678S9O0 p w inside
  · subst k
    have same : P369L3678S10O0.box = b := Option.some.inj (sourceP369L3678S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0027.rowP369L3678S10O0 p w inside
  · subst k
    have same : P369L3678S20O0.box = b := Option.some.inj (sourceP369L3678S20O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0027.rowP369L3678S20O0 p w inside
  · subst k
    have same : P369L3678S21O0.box = b := Option.some.inj (sourceP369L3678S21O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0027.rowP369L3678S21O0 p w inside
  · subst k
    have same : P369L3745S0O0.box = b := Option.some.inj (sourceP369L3745S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0027.rowP369L3745S0O0 p w inside
  · subst k
    have same : P369L3745S1O0.box = b := Option.some.inj (sourceP369L3745S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0027.rowP369L3745S1O0 p w inside
  · subst k
    have same : P369L3766S1O0.box = b := Option.some.inj (sourceP369L3766S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0027.rowP369L3766S1O0 p w inside
  · subst k
    have same : P369L3880S0O0.box = b := Option.some.inj (sourceP369L3880S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0027.rowP369L3880S0O0 p w inside
  · subst k
    have same : P369L3880S1O0.box = b := Option.some.inj (sourceP369L3880S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0027.rowP369L3880S1O0 p w inside
  · subst k
    have same : P369L3880S2O0.box = b := Option.some.inj (sourceP369L3880S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0027.rowP369L3880S2O0 p w inside
  · subst k
    have same : P369L3880S3O0.box = b := Option.some.inj (sourceP369L3880S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0027.rowP369L3880S3O0 p w inside
  · subst k
    have same : P369L3880S4O0.box = b := Option.some.inj (sourceP369L3880S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0027.rowP369L3880S4O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0369Block0027
