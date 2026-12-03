import Cloud.Route.Crop.AppliedLinksPart0513Block0044
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0513Block0044
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((513,9590,18,0),P513L9590S18O0.box),((513,9590,20,0),P513L9590S20O0.box),((513,9590,21,0),P513L9590S21O0.box),((513,9590,23,0),P513L9590S23O0.box),((513,9590,24,0),P513L9590S24O0.box),((513,9600,0,0),P513L9600S0O0.box),((513,9611,2,0),P513L9611S2O0.box),((513,9613,0,0),P513L9613S0O0.box),((513,9613,1,0),P513L9613S1O0.box),((513,9613,2,0),P513L9613S2O0.box),((513,9613,3,0),P513L9613S3O0.box),((513,9613,4,0),P513L9613S4O0.box),((513,9613,5,0),P513L9613S5O0.box),((513,9613,6,0),P513L9613S6O0.box),((513,9613,7,0),P513L9613S7O0.box),((513,9615,0,0),P513L9615S0O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP513L9590S18O0 : source (513,9590,18,0) = some P513L9590S18O0.box := by decide +kernel
theorem sourceP513L9590S20O0 : source (513,9590,20,0) = some P513L9590S20O0.box := by decide +kernel
theorem sourceP513L9590S21O0 : source (513,9590,21,0) = some P513L9590S21O0.box := by decide +kernel
theorem sourceP513L9590S23O0 : source (513,9590,23,0) = some P513L9590S23O0.box := by decide +kernel
theorem sourceP513L9590S24O0 : source (513,9590,24,0) = some P513L9590S24O0.box := by decide +kernel
theorem sourceP513L9600S0O0 : source (513,9600,0,0) = some P513L9600S0O0.box := by decide +kernel
theorem sourceP513L9611S2O0 : source (513,9611,2,0) = some P513L9611S2O0.box := by decide +kernel
theorem sourceP513L9613S0O0 : source (513,9613,0,0) = some P513L9613S0O0.box := by decide +kernel
theorem sourceP513L9613S1O0 : source (513,9613,1,0) = some P513L9613S1O0.box := by decide +kernel
theorem sourceP513L9613S2O0 : source (513,9613,2,0) = some P513L9613S2O0.box := by decide +kernel
theorem sourceP513L9613S3O0 : source (513,9613,3,0) = some P513L9613S3O0.box := by decide +kernel
theorem sourceP513L9613S4O0 : source (513,9613,4,0) = some P513L9613S4O0.box := by decide +kernel
theorem sourceP513L9613S5O0 : source (513,9613,5,0) = some P513L9613S5O0.box := by decide +kernel
theorem sourceP513L9613S6O0 : source (513,9613,6,0) = some P513L9613S6O0.box := by decide +kernel
theorem sourceP513L9613S7O0 : source (513,9613,7,0) = some P513L9613S7O0.box := by decide +kernel
theorem sourceP513L9615S0O0 : source (513,9615,0,0) = some P513L9615S0O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (513,9590,18,0) ∨ k = (513,9590,20,0) ∨ k = (513,9590,21,0) ∨ k = (513,9590,23,0) ∨ k = (513,9590,24,0) ∨ k = (513,9600,0,0) ∨ k = (513,9611,2,0) ∨ k = (513,9613,0,0) ∨ k = (513,9613,1,0) ∨ k = (513,9613,2,0) ∨ k = (513,9613,3,0) ∨ k = (513,9613,4,0) ∨ k = (513,9613,5,0) ∨ k = (513,9613,6,0) ∨ k = (513,9613,7,0) ∨ k = (513,9615,0,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0513.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P513L9590S18O0.box = b := Option.some.inj (sourceP513L9590S18O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0044.rowP513L9590S18O0 p w inside
  · subst k
    have same : P513L9590S20O0.box = b := Option.some.inj (sourceP513L9590S20O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0044.rowP513L9590S20O0 p w inside
  · subst k
    have same : P513L9590S21O0.box = b := Option.some.inj (sourceP513L9590S21O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0044.rowP513L9590S21O0 p w inside
  · subst k
    have same : P513L9590S23O0.box = b := Option.some.inj (sourceP513L9590S23O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0044.rowP513L9590S23O0 p w inside
  · subst k
    have same : P513L9590S24O0.box = b := Option.some.inj (sourceP513L9590S24O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0044.rowP513L9590S24O0 p w inside
  · subst k
    have same : P513L9600S0O0.box = b := Option.some.inj (sourceP513L9600S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0044.rowP513L9600S0O0 p w inside
  · subst k
    have same : P513L9611S2O0.box = b := Option.some.inj (sourceP513L9611S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0044.rowP513L9611S2O0 p w inside
  · subst k
    have same : P513L9613S0O0.box = b := Option.some.inj (sourceP513L9613S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0044.rowP513L9613S0O0 p w inside
  · subst k
    have same : P513L9613S1O0.box = b := Option.some.inj (sourceP513L9613S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0044.rowP513L9613S1O0 p w inside
  · subst k
    have same : P513L9613S2O0.box = b := Option.some.inj (sourceP513L9613S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0044.rowP513L9613S2O0 p w inside
  · subst k
    have same : P513L9613S3O0.box = b := Option.some.inj (sourceP513L9613S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0044.rowP513L9613S3O0 p w inside
  · subst k
    have same : P513L9613S4O0.box = b := Option.some.inj (sourceP513L9613S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0044.rowP513L9613S4O0 p w inside
  · subst k
    have same : P513L9613S5O0.box = b := Option.some.inj (sourceP513L9613S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0044.rowP513L9613S5O0 p w inside
  · subst k
    have same : P513L9613S6O0.box = b := Option.some.inj (sourceP513L9613S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0044.rowP513L9613S6O0 p w inside
  · subst k
    have same : P513L9613S7O0.box = b := Option.some.inj (sourceP513L9613S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0044.rowP513L9613S7O0 p w inside
  · subst k
    have same : P513L9615S0O0.box = b := Option.some.inj (sourceP513L9615S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0044.rowP513L9615S0O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0513Block0044
