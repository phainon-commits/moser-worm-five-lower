import Cloud.Route.Crop.AppliedLinksPart0513Block0033
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0513Block0033
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((513,7592,4,0),P513L7592S4O0.box),((513,7592,6,0),P513L7592S6O0.box),((513,7592,8,0),P513L7592S8O0.box),((513,7592,9,0),P513L7592S9O0.box),((513,7592,10,0),P513L7592S10O0.box),((513,7595,2,0),P513L7595S2O0.box),((513,7595,3,0),P513L7595S3O0.box),((513,7596,0,0),P513L7596S0O0.box),((513,7596,1,0),P513L7596S1O0.box),((513,7596,5,0),P513L7596S5O0.box),((513,7596,9,0),P513L7596S9O0.box),((513,7612,0,0),P513L7612S0O0.box),((513,7612,2,0),P513L7612S2O0.box),((513,7612,4,0),P513L7612S4O0.box),((513,7613,9,0),P513L7613S9O0.box),((513,7622,1,0),P513L7622S1O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP513L7592S4O0 : source (513,7592,4,0) = some P513L7592S4O0.box := by decide +kernel
theorem sourceP513L7592S6O0 : source (513,7592,6,0) = some P513L7592S6O0.box := by decide +kernel
theorem sourceP513L7592S8O0 : source (513,7592,8,0) = some P513L7592S8O0.box := by decide +kernel
theorem sourceP513L7592S9O0 : source (513,7592,9,0) = some P513L7592S9O0.box := by decide +kernel
theorem sourceP513L7592S10O0 : source (513,7592,10,0) = some P513L7592S10O0.box := by decide +kernel
theorem sourceP513L7595S2O0 : source (513,7595,2,0) = some P513L7595S2O0.box := by decide +kernel
theorem sourceP513L7595S3O0 : source (513,7595,3,0) = some P513L7595S3O0.box := by decide +kernel
theorem sourceP513L7596S0O0 : source (513,7596,0,0) = some P513L7596S0O0.box := by decide +kernel
theorem sourceP513L7596S1O0 : source (513,7596,1,0) = some P513L7596S1O0.box := by decide +kernel
theorem sourceP513L7596S5O0 : source (513,7596,5,0) = some P513L7596S5O0.box := by decide +kernel
theorem sourceP513L7596S9O0 : source (513,7596,9,0) = some P513L7596S9O0.box := by decide +kernel
theorem sourceP513L7612S0O0 : source (513,7612,0,0) = some P513L7612S0O0.box := by decide +kernel
theorem sourceP513L7612S2O0 : source (513,7612,2,0) = some P513L7612S2O0.box := by decide +kernel
theorem sourceP513L7612S4O0 : source (513,7612,4,0) = some P513L7612S4O0.box := by decide +kernel
theorem sourceP513L7613S9O0 : source (513,7613,9,0) = some P513L7613S9O0.box := by decide +kernel
theorem sourceP513L7622S1O0 : source (513,7622,1,0) = some P513L7622S1O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (513,7592,4,0) ∨ k = (513,7592,6,0) ∨ k = (513,7592,8,0) ∨ k = (513,7592,9,0) ∨ k = (513,7592,10,0) ∨ k = (513,7595,2,0) ∨ k = (513,7595,3,0) ∨ k = (513,7596,0,0) ∨ k = (513,7596,1,0) ∨ k = (513,7596,5,0) ∨ k = (513,7596,9,0) ∨ k = (513,7612,0,0) ∨ k = (513,7612,2,0) ∨ k = (513,7612,4,0) ∨ k = (513,7613,9,0) ∨ k = (513,7622,1,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0513.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P513L7592S4O0.box = b := Option.some.inj (sourceP513L7592S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0033.rowP513L7592S4O0 p w inside
  · subst k
    have same : P513L7592S6O0.box = b := Option.some.inj (sourceP513L7592S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0033.rowP513L7592S6O0 p w inside
  · subst k
    have same : P513L7592S8O0.box = b := Option.some.inj (sourceP513L7592S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0033.rowP513L7592S8O0 p w inside
  · subst k
    have same : P513L7592S9O0.box = b := Option.some.inj (sourceP513L7592S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0033.rowP513L7592S9O0 p w inside
  · subst k
    have same : P513L7592S10O0.box = b := Option.some.inj (sourceP513L7592S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0033.rowP513L7592S10O0 p w inside
  · subst k
    have same : P513L7595S2O0.box = b := Option.some.inj (sourceP513L7595S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0033.rowP513L7595S2O0 p w inside
  · subst k
    have same : P513L7595S3O0.box = b := Option.some.inj (sourceP513L7595S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0033.rowP513L7595S3O0 p w inside
  · subst k
    have same : P513L7596S0O0.box = b := Option.some.inj (sourceP513L7596S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0033.rowP513L7596S0O0 p w inside
  · subst k
    have same : P513L7596S1O0.box = b := Option.some.inj (sourceP513L7596S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0033.rowP513L7596S1O0 p w inside
  · subst k
    have same : P513L7596S5O0.box = b := Option.some.inj (sourceP513L7596S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0033.rowP513L7596S5O0 p w inside
  · subst k
    have same : P513L7596S9O0.box = b := Option.some.inj (sourceP513L7596S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0033.rowP513L7596S9O0 p w inside
  · subst k
    have same : P513L7612S0O0.box = b := Option.some.inj (sourceP513L7612S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0033.rowP513L7612S0O0 p w inside
  · subst k
    have same : P513L7612S2O0.box = b := Option.some.inj (sourceP513L7612S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0033.rowP513L7612S2O0 p w inside
  · subst k
    have same : P513L7612S4O0.box = b := Option.some.inj (sourceP513L7612S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0033.rowP513L7612S4O0 p w inside
  · subst k
    have same : P513L7613S9O0.box = b := Option.some.inj (sourceP513L7613S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0033.rowP513L7613S9O0 p w inside
  · subst k
    have same : P513L7622S1O0.box = b := Option.some.inj (sourceP513L7622S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0033.rowP513L7622S1O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0513Block0033
