import Cloud.Route.Crop.AppliedLinksPart0000Block0024
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0000Block0024
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((0,9983,0,0),P0L9983S0O0.box),((0,9983,1,0),P0L9983S1O0.box),((0,9983,3,0),P0L9983S3O0.box),((0,9983,4,0),P0L9983S4O0.box),((0,9983,7,0),P0L9983S7O0.box),((0,9983,10,0),P0L9983S10O0.box),((0,9983,11,0),P0L9983S11O0.box),((0,9986,0,0),P0L9986S0O0.box),((0,10007,0,0),P0L10007S0O0.box),((0,10013,0,0),P0L10013S0O0.box),((0,10013,1,0),P0L10013S1O0.box),((0,10013,2,0),P0L10013S2O0.box),((0,10013,3,0),P0L10013S3O0.box),((0,10013,4,0),P0L10013S4O0.box),((0,10013,5,0),P0L10013S5O0.box),((0,10013,7,0),P0L10013S7O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP0L9983S0O0 : source (0,9983,0,0) = some P0L9983S0O0.box := by decide +kernel
theorem sourceP0L9983S1O0 : source (0,9983,1,0) = some P0L9983S1O0.box := by decide +kernel
theorem sourceP0L9983S3O0 : source (0,9983,3,0) = some P0L9983S3O0.box := by decide +kernel
theorem sourceP0L9983S4O0 : source (0,9983,4,0) = some P0L9983S4O0.box := by decide +kernel
theorem sourceP0L9983S7O0 : source (0,9983,7,0) = some P0L9983S7O0.box := by decide +kernel
theorem sourceP0L9983S10O0 : source (0,9983,10,0) = some P0L9983S10O0.box := by decide +kernel
theorem sourceP0L9983S11O0 : source (0,9983,11,0) = some P0L9983S11O0.box := by decide +kernel
theorem sourceP0L9986S0O0 : source (0,9986,0,0) = some P0L9986S0O0.box := by decide +kernel
theorem sourceP0L10007S0O0 : source (0,10007,0,0) = some P0L10007S0O0.box := by decide +kernel
theorem sourceP0L10013S0O0 : source (0,10013,0,0) = some P0L10013S0O0.box := by decide +kernel
theorem sourceP0L10013S1O0 : source (0,10013,1,0) = some P0L10013S1O0.box := by decide +kernel
theorem sourceP0L10013S2O0 : source (0,10013,2,0) = some P0L10013S2O0.box := by decide +kernel
theorem sourceP0L10013S3O0 : source (0,10013,3,0) = some P0L10013S3O0.box := by decide +kernel
theorem sourceP0L10013S4O0 : source (0,10013,4,0) = some P0L10013S4O0.box := by decide +kernel
theorem sourceP0L10013S5O0 : source (0,10013,5,0) = some P0L10013S5O0.box := by decide +kernel
theorem sourceP0L10013S7O0 : source (0,10013,7,0) = some P0L10013S7O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (0,9983,0,0) ∨ k = (0,9983,1,0) ∨ k = (0,9983,3,0) ∨ k = (0,9983,4,0) ∨ k = (0,9983,7,0) ∨ k = (0,9983,10,0) ∨ k = (0,9983,11,0) ∨ k = (0,9986,0,0) ∨ k = (0,10007,0,0) ∨ k = (0,10013,0,0) ∨ k = (0,10013,1,0) ∨ k = (0,10013,2,0) ∨ k = (0,10013,3,0) ∨ k = (0,10013,4,0) ∨ k = (0,10013,5,0) ∨ k = (0,10013,7,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0000.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P0L9983S0O0.box = b := Option.some.inj (sourceP0L9983S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0024.rowP0L9983S0O0 p w inside
  · subst k
    have same : P0L9983S1O0.box = b := Option.some.inj (sourceP0L9983S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0024.rowP0L9983S1O0 p w inside
  · subst k
    have same : P0L9983S3O0.box = b := Option.some.inj (sourceP0L9983S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0024.rowP0L9983S3O0 p w inside
  · subst k
    have same : P0L9983S4O0.box = b := Option.some.inj (sourceP0L9983S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0024.rowP0L9983S4O0 p w inside
  · subst k
    have same : P0L9983S7O0.box = b := Option.some.inj (sourceP0L9983S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0024.rowP0L9983S7O0 p w inside
  · subst k
    have same : P0L9983S10O0.box = b := Option.some.inj (sourceP0L9983S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0024.rowP0L9983S10O0 p w inside
  · subst k
    have same : P0L9983S11O0.box = b := Option.some.inj (sourceP0L9983S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0024.rowP0L9983S11O0 p w inside
  · subst k
    have same : P0L9986S0O0.box = b := Option.some.inj (sourceP0L9986S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0024.rowP0L9986S0O0 p w inside
  · subst k
    have same : P0L10007S0O0.box = b := Option.some.inj (sourceP0L10007S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0024.rowP0L10007S0O0 p w inside
  · subst k
    have same : P0L10013S0O0.box = b := Option.some.inj (sourceP0L10013S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0024.rowP0L10013S0O0 p w inside
  · subst k
    have same : P0L10013S1O0.box = b := Option.some.inj (sourceP0L10013S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0024.rowP0L10013S1O0 p w inside
  · subst k
    have same : P0L10013S2O0.box = b := Option.some.inj (sourceP0L10013S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0024.rowP0L10013S2O0 p w inside
  · subst k
    have same : P0L10013S3O0.box = b := Option.some.inj (sourceP0L10013S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0024.rowP0L10013S3O0 p w inside
  · subst k
    have same : P0L10013S4O0.box = b := Option.some.inj (sourceP0L10013S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0024.rowP0L10013S4O0 p w inside
  · subst k
    have same : P0L10013S5O0.box = b := Option.some.inj (sourceP0L10013S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0024.rowP0L10013S5O0 p w inside
  · subst k
    have same : P0L10013S7O0.box = b := Option.some.inj (sourceP0L10013S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0000Block0024.rowP0L10013S7O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0000Block0024
