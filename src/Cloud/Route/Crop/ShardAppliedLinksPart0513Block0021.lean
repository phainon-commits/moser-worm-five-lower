import Cloud.Route.Crop.AppliedLinksPart0513Block0021
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0513Block0021
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((513,6660,5,0),P513L6660S5O0.box),((513,6662,3,0),P513L6662S3O0.box),((513,6676,3,0),P513L6676S3O0.box),((513,6676,7,0),P513L6676S7O0.box),((513,6680,2,0),P513L6680S2O0.box),((513,6680,4,0),P513L6680S4O0.box),((513,6683,0,0),P513L6683S0O0.box),((513,6696,0,0),P513L6696S0O0.box),((513,6712,2,0),P513L6712S2O0.box),((513,6712,3,0),P513L6712S3O0.box),((513,6712,6,0),P513L6712S6O0.box),((513,6712,7,0),P513L6712S7O0.box),((513,6712,8,0),P513L6712S8O0.box),((513,6712,9,0),P513L6712S9O0.box),((513,6713,3,0),P513L6713S3O0.box),((513,6713,4,0),P513L6713S4O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP513L6660S5O0 : source (513,6660,5,0) = some P513L6660S5O0.box := by decide +kernel
theorem sourceP513L6662S3O0 : source (513,6662,3,0) = some P513L6662S3O0.box := by decide +kernel
theorem sourceP513L6676S3O0 : source (513,6676,3,0) = some P513L6676S3O0.box := by decide +kernel
theorem sourceP513L6676S7O0 : source (513,6676,7,0) = some P513L6676S7O0.box := by decide +kernel
theorem sourceP513L6680S2O0 : source (513,6680,2,0) = some P513L6680S2O0.box := by decide +kernel
theorem sourceP513L6680S4O0 : source (513,6680,4,0) = some P513L6680S4O0.box := by decide +kernel
theorem sourceP513L6683S0O0 : source (513,6683,0,0) = some P513L6683S0O0.box := by decide +kernel
theorem sourceP513L6696S0O0 : source (513,6696,0,0) = some P513L6696S0O0.box := by decide +kernel
theorem sourceP513L6712S2O0 : source (513,6712,2,0) = some P513L6712S2O0.box := by decide +kernel
theorem sourceP513L6712S3O0 : source (513,6712,3,0) = some P513L6712S3O0.box := by decide +kernel
theorem sourceP513L6712S6O0 : source (513,6712,6,0) = some P513L6712S6O0.box := by decide +kernel
theorem sourceP513L6712S7O0 : source (513,6712,7,0) = some P513L6712S7O0.box := by decide +kernel
theorem sourceP513L6712S8O0 : source (513,6712,8,0) = some P513L6712S8O0.box := by decide +kernel
theorem sourceP513L6712S9O0 : source (513,6712,9,0) = some P513L6712S9O0.box := by decide +kernel
theorem sourceP513L6713S3O0 : source (513,6713,3,0) = some P513L6713S3O0.box := by decide +kernel
theorem sourceP513L6713S4O0 : source (513,6713,4,0) = some P513L6713S4O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (513,6660,5,0) ∨ k = (513,6662,3,0) ∨ k = (513,6676,3,0) ∨ k = (513,6676,7,0) ∨ k = (513,6680,2,0) ∨ k = (513,6680,4,0) ∨ k = (513,6683,0,0) ∨ k = (513,6696,0,0) ∨ k = (513,6712,2,0) ∨ k = (513,6712,3,0) ∨ k = (513,6712,6,0) ∨ k = (513,6712,7,0) ∨ k = (513,6712,8,0) ∨ k = (513,6712,9,0) ∨ k = (513,6713,3,0) ∨ k = (513,6713,4,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0513.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P513L6660S5O0.box = b := Option.some.inj (sourceP513L6660S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0021.rowP513L6660S5O0 p w inside
  · subst k
    have same : P513L6662S3O0.box = b := Option.some.inj (sourceP513L6662S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0021.rowP513L6662S3O0 p w inside
  · subst k
    have same : P513L6676S3O0.box = b := Option.some.inj (sourceP513L6676S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0021.rowP513L6676S3O0 p w inside
  · subst k
    have same : P513L6676S7O0.box = b := Option.some.inj (sourceP513L6676S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0021.rowP513L6676S7O0 p w inside
  · subst k
    have same : P513L6680S2O0.box = b := Option.some.inj (sourceP513L6680S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0021.rowP513L6680S2O0 p w inside
  · subst k
    have same : P513L6680S4O0.box = b := Option.some.inj (sourceP513L6680S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0021.rowP513L6680S4O0 p w inside
  · subst k
    have same : P513L6683S0O0.box = b := Option.some.inj (sourceP513L6683S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0021.rowP513L6683S0O0 p w inside
  · subst k
    have same : P513L6696S0O0.box = b := Option.some.inj (sourceP513L6696S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0021.rowP513L6696S0O0 p w inside
  · subst k
    have same : P513L6712S2O0.box = b := Option.some.inj (sourceP513L6712S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0021.rowP513L6712S2O0 p w inside
  · subst k
    have same : P513L6712S3O0.box = b := Option.some.inj (sourceP513L6712S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0021.rowP513L6712S3O0 p w inside
  · subst k
    have same : P513L6712S6O0.box = b := Option.some.inj (sourceP513L6712S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0021.rowP513L6712S6O0 p w inside
  · subst k
    have same : P513L6712S7O0.box = b := Option.some.inj (sourceP513L6712S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0021.rowP513L6712S7O0 p w inside
  · subst k
    have same : P513L6712S8O0.box = b := Option.some.inj (sourceP513L6712S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0021.rowP513L6712S8O0 p w inside
  · subst k
    have same : P513L6712S9O0.box = b := Option.some.inj (sourceP513L6712S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0021.rowP513L6712S9O0 p w inside
  · subst k
    have same : P513L6713S3O0.box = b := Option.some.inj (sourceP513L6713S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0021.rowP513L6713S3O0 p w inside
  · subst k
    have same : P513L6713S4O0.box = b := Option.some.inj (sourceP513L6713S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0021.rowP513L6713S4O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0513Block0021
