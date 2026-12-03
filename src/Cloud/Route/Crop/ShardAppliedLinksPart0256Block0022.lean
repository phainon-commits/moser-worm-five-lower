import Cloud.Route.Crop.AppliedLinksPart0256Block0022
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0256Block0022
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((256,8994,4,0),P256L8994S4O0.box),((256,8994,5,0),P256L8994S5O0.box),((256,8994,6,0),P256L8994S6O0.box),((256,8994,7,0),P256L8994S7O0.box),((256,8999,0,0),P256L8999S0O0.box),((256,9002,0,0),P256L9002S0O0.box),((256,9002,1,0),P256L9002S1O0.box),((256,9002,2,0),P256L9002S2O0.box),((256,9002,3,0),P256L9002S3O0.box),((256,9002,4,0),P256L9002S4O0.box),((256,9007,0,0),P256L9007S0O0.box),((256,9007,1,0),P256L9007S1O0.box),((256,9007,2,0),P256L9007S2O0.box),((256,9007,3,0),P256L9007S3O0.box),((256,9008,0,0),P256L9008S0O0.box),((256,9008,1,0),P256L9008S1O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP256L8994S4O0 : source (256,8994,4,0) = some P256L8994S4O0.box := by decide +kernel
theorem sourceP256L8994S5O0 : source (256,8994,5,0) = some P256L8994S5O0.box := by decide +kernel
theorem sourceP256L8994S6O0 : source (256,8994,6,0) = some P256L8994S6O0.box := by decide +kernel
theorem sourceP256L8994S7O0 : source (256,8994,7,0) = some P256L8994S7O0.box := by decide +kernel
theorem sourceP256L8999S0O0 : source (256,8999,0,0) = some P256L8999S0O0.box := by decide +kernel
theorem sourceP256L9002S0O0 : source (256,9002,0,0) = some P256L9002S0O0.box := by decide +kernel
theorem sourceP256L9002S1O0 : source (256,9002,1,0) = some P256L9002S1O0.box := by decide +kernel
theorem sourceP256L9002S2O0 : source (256,9002,2,0) = some P256L9002S2O0.box := by decide +kernel
theorem sourceP256L9002S3O0 : source (256,9002,3,0) = some P256L9002S3O0.box := by decide +kernel
theorem sourceP256L9002S4O0 : source (256,9002,4,0) = some P256L9002S4O0.box := by decide +kernel
theorem sourceP256L9007S0O0 : source (256,9007,0,0) = some P256L9007S0O0.box := by decide +kernel
theorem sourceP256L9007S1O0 : source (256,9007,1,0) = some P256L9007S1O0.box := by decide +kernel
theorem sourceP256L9007S2O0 : source (256,9007,2,0) = some P256L9007S2O0.box := by decide +kernel
theorem sourceP256L9007S3O0 : source (256,9007,3,0) = some P256L9007S3O0.box := by decide +kernel
theorem sourceP256L9008S0O0 : source (256,9008,0,0) = some P256L9008S0O0.box := by decide +kernel
theorem sourceP256L9008S1O0 : source (256,9008,1,0) = some P256L9008S1O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (256,8994,4,0) ∨ k = (256,8994,5,0) ∨ k = (256,8994,6,0) ∨ k = (256,8994,7,0) ∨ k = (256,8999,0,0) ∨ k = (256,9002,0,0) ∨ k = (256,9002,1,0) ∨ k = (256,9002,2,0) ∨ k = (256,9002,3,0) ∨ k = (256,9002,4,0) ∨ k = (256,9007,0,0) ∨ k = (256,9007,1,0) ∨ k = (256,9007,2,0) ∨ k = (256,9007,3,0) ∨ k = (256,9008,0,0) ∨ k = (256,9008,1,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0256.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P256L8994S4O0.box = b := Option.some.inj (sourceP256L8994S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0022.rowP256L8994S4O0 p w inside
  · subst k
    have same : P256L8994S5O0.box = b := Option.some.inj (sourceP256L8994S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0022.rowP256L8994S5O0 p w inside
  · subst k
    have same : P256L8994S6O0.box = b := Option.some.inj (sourceP256L8994S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0022.rowP256L8994S6O0 p w inside
  · subst k
    have same : P256L8994S7O0.box = b := Option.some.inj (sourceP256L8994S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0022.rowP256L8994S7O0 p w inside
  · subst k
    have same : P256L8999S0O0.box = b := Option.some.inj (sourceP256L8999S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0022.rowP256L8999S0O0 p w inside
  · subst k
    have same : P256L9002S0O0.box = b := Option.some.inj (sourceP256L9002S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0022.rowP256L9002S0O0 p w inside
  · subst k
    have same : P256L9002S1O0.box = b := Option.some.inj (sourceP256L9002S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0022.rowP256L9002S1O0 p w inside
  · subst k
    have same : P256L9002S2O0.box = b := Option.some.inj (sourceP256L9002S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0022.rowP256L9002S2O0 p w inside
  · subst k
    have same : P256L9002S3O0.box = b := Option.some.inj (sourceP256L9002S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0022.rowP256L9002S3O0 p w inside
  · subst k
    have same : P256L9002S4O0.box = b := Option.some.inj (sourceP256L9002S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0022.rowP256L9002S4O0 p w inside
  · subst k
    have same : P256L9007S0O0.box = b := Option.some.inj (sourceP256L9007S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0022.rowP256L9007S0O0 p w inside
  · subst k
    have same : P256L9007S1O0.box = b := Option.some.inj (sourceP256L9007S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0022.rowP256L9007S1O0 p w inside
  · subst k
    have same : P256L9007S2O0.box = b := Option.some.inj (sourceP256L9007S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0022.rowP256L9007S2O0 p w inside
  · subst k
    have same : P256L9007S3O0.box = b := Option.some.inj (sourceP256L9007S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0022.rowP256L9007S3O0 p w inside
  · subst k
    have same : P256L9008S0O0.box = b := Option.some.inj (sourceP256L9008S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0022.rowP256L9008S0O0 p w inside
  · subst k
    have same : P256L9008S1O0.box = b := Option.some.inj (sourceP256L9008S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0256Block0022.rowP256L9008S1O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0256Block0022
