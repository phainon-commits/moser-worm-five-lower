import Cloud.Route.Crop.AppliedLinksPart0369Block0029
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0369Block0029
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((369,3917,9,0),P369L3917S9O0.box),((369,3990,1,0),P369L3990S1O0.box),((369,3990,2,0),P369L3990S2O0.box),((369,3990,3,0),P369L3990S3O0.box),((369,3991,1,0),P369L3991S1O0.box),((369,3991,2,0),P369L3991S2O0.box),((369,3991,6,0),P369L3991S6O0.box),((369,3991,9,0),P369L3991S9O0.box),((369,4047,0,0),P369L4047S0O0.box),((369,4047,1,0),P369L4047S1O0.box),((369,4047,2,0),P369L4047S2O0.box),((369,4047,3,0),P369L4047S3O0.box),((369,4125,0,0),P369L4125S0O0.box),((369,4125,1,0),P369L4125S1O0.box),((369,4128,2,0),P369L4128S2O0.box),((369,4128,4,0),P369L4128S4O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP369L3917S9O0 : source (369,3917,9,0) = some P369L3917S9O0.box := by decide +kernel
theorem sourceP369L3990S1O0 : source (369,3990,1,0) = some P369L3990S1O0.box := by decide +kernel
theorem sourceP369L3990S2O0 : source (369,3990,2,0) = some P369L3990S2O0.box := by decide +kernel
theorem sourceP369L3990S3O0 : source (369,3990,3,0) = some P369L3990S3O0.box := by decide +kernel
theorem sourceP369L3991S1O0 : source (369,3991,1,0) = some P369L3991S1O0.box := by decide +kernel
theorem sourceP369L3991S2O0 : source (369,3991,2,0) = some P369L3991S2O0.box := by decide +kernel
theorem sourceP369L3991S6O0 : source (369,3991,6,0) = some P369L3991S6O0.box := by decide +kernel
theorem sourceP369L3991S9O0 : source (369,3991,9,0) = some P369L3991S9O0.box := by decide +kernel
theorem sourceP369L4047S0O0 : source (369,4047,0,0) = some P369L4047S0O0.box := by decide +kernel
theorem sourceP369L4047S1O0 : source (369,4047,1,0) = some P369L4047S1O0.box := by decide +kernel
theorem sourceP369L4047S2O0 : source (369,4047,2,0) = some P369L4047S2O0.box := by decide +kernel
theorem sourceP369L4047S3O0 : source (369,4047,3,0) = some P369L4047S3O0.box := by decide +kernel
theorem sourceP369L4125S0O0 : source (369,4125,0,0) = some P369L4125S0O0.box := by decide +kernel
theorem sourceP369L4125S1O0 : source (369,4125,1,0) = some P369L4125S1O0.box := by decide +kernel
theorem sourceP369L4128S2O0 : source (369,4128,2,0) = some P369L4128S2O0.box := by decide +kernel
theorem sourceP369L4128S4O0 : source (369,4128,4,0) = some P369L4128S4O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (369,3917,9,0) ∨ k = (369,3990,1,0) ∨ k = (369,3990,2,0) ∨ k = (369,3990,3,0) ∨ k = (369,3991,1,0) ∨ k = (369,3991,2,0) ∨ k = (369,3991,6,0) ∨ k = (369,3991,9,0) ∨ k = (369,4047,0,0) ∨ k = (369,4047,1,0) ∨ k = (369,4047,2,0) ∨ k = (369,4047,3,0) ∨ k = (369,4125,0,0) ∨ k = (369,4125,1,0) ∨ k = (369,4128,2,0) ∨ k = (369,4128,4,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0369.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P369L3917S9O0.box = b := Option.some.inj (sourceP369L3917S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0029.rowP369L3917S9O0 p w inside
  · subst k
    have same : P369L3990S1O0.box = b := Option.some.inj (sourceP369L3990S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0029.rowP369L3990S1O0 p w inside
  · subst k
    have same : P369L3990S2O0.box = b := Option.some.inj (sourceP369L3990S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0029.rowP369L3990S2O0 p w inside
  · subst k
    have same : P369L3990S3O0.box = b := Option.some.inj (sourceP369L3990S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0029.rowP369L3990S3O0 p w inside
  · subst k
    have same : P369L3991S1O0.box = b := Option.some.inj (sourceP369L3991S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0029.rowP369L3991S1O0 p w inside
  · subst k
    have same : P369L3991S2O0.box = b := Option.some.inj (sourceP369L3991S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0029.rowP369L3991S2O0 p w inside
  · subst k
    have same : P369L3991S6O0.box = b := Option.some.inj (sourceP369L3991S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0029.rowP369L3991S6O0 p w inside
  · subst k
    have same : P369L3991S9O0.box = b := Option.some.inj (sourceP369L3991S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0029.rowP369L3991S9O0 p w inside
  · subst k
    have same : P369L4047S0O0.box = b := Option.some.inj (sourceP369L4047S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0029.rowP369L4047S0O0 p w inside
  · subst k
    have same : P369L4047S1O0.box = b := Option.some.inj (sourceP369L4047S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0029.rowP369L4047S1O0 p w inside
  · subst k
    have same : P369L4047S2O0.box = b := Option.some.inj (sourceP369L4047S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0029.rowP369L4047S2O0 p w inside
  · subst k
    have same : P369L4047S3O0.box = b := Option.some.inj (sourceP369L4047S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0029.rowP369L4047S3O0 p w inside
  · subst k
    have same : P369L4125S0O0.box = b := Option.some.inj (sourceP369L4125S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0029.rowP369L4125S0O0 p w inside
  · subst k
    have same : P369L4125S1O0.box = b := Option.some.inj (sourceP369L4125S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0029.rowP369L4125S1O0 p w inside
  · subst k
    have same : P369L4128S2O0.box = b := Option.some.inj (sourceP369L4128S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0029.rowP369L4128S2O0 p w inside
  · subst k
    have same : P369L4128S4O0.box = b := Option.some.inj (sourceP369L4128S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0029.rowP369L4128S4O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0369Block0029
