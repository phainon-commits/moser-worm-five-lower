import Cloud.Route.Crop.AppliedLinksPart0513Block0043
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0513Block0043
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((513,9583,2,0),P513L9583S2O0.box),((513,9586,0,0),P513L9586S0O0.box),((513,9588,0,0),P513L9588S0O0.box),((513,9590,0,0),P513L9590S0O0.box),((513,9590,1,0),P513L9590S1O0.box),((513,9590,2,0),P513L9590S2O0.box),((513,9590,4,0),P513L9590S4O0.box),((513,9590,5,0),P513L9590S5O0.box),((513,9590,6,0),P513L9590S6O0.box),((513,9590,7,0),P513L9590S7O0.box),((513,9590,8,0),P513L9590S8O0.box),((513,9590,11,0),P513L9590S11O0.box),((513,9590,14,0),P513L9590S14O0.box),((513,9590,15,0),P513L9590S15O0.box),((513,9590,16,0),P513L9590S16O0.box),((513,9590,17,0),P513L9590S17O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP513L9583S2O0 : source (513,9583,2,0) = some P513L9583S2O0.box := by decide +kernel
theorem sourceP513L9586S0O0 : source (513,9586,0,0) = some P513L9586S0O0.box := by decide +kernel
theorem sourceP513L9588S0O0 : source (513,9588,0,0) = some P513L9588S0O0.box := by decide +kernel
theorem sourceP513L9590S0O0 : source (513,9590,0,0) = some P513L9590S0O0.box := by decide +kernel
theorem sourceP513L9590S1O0 : source (513,9590,1,0) = some P513L9590S1O0.box := by decide +kernel
theorem sourceP513L9590S2O0 : source (513,9590,2,0) = some P513L9590S2O0.box := by decide +kernel
theorem sourceP513L9590S4O0 : source (513,9590,4,0) = some P513L9590S4O0.box := by decide +kernel
theorem sourceP513L9590S5O0 : source (513,9590,5,0) = some P513L9590S5O0.box := by decide +kernel
theorem sourceP513L9590S6O0 : source (513,9590,6,0) = some P513L9590S6O0.box := by decide +kernel
theorem sourceP513L9590S7O0 : source (513,9590,7,0) = some P513L9590S7O0.box := by decide +kernel
theorem sourceP513L9590S8O0 : source (513,9590,8,0) = some P513L9590S8O0.box := by decide +kernel
theorem sourceP513L9590S11O0 : source (513,9590,11,0) = some P513L9590S11O0.box := by decide +kernel
theorem sourceP513L9590S14O0 : source (513,9590,14,0) = some P513L9590S14O0.box := by decide +kernel
theorem sourceP513L9590S15O0 : source (513,9590,15,0) = some P513L9590S15O0.box := by decide +kernel
theorem sourceP513L9590S16O0 : source (513,9590,16,0) = some P513L9590S16O0.box := by decide +kernel
theorem sourceP513L9590S17O0 : source (513,9590,17,0) = some P513L9590S17O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (513,9583,2,0) ∨ k = (513,9586,0,0) ∨ k = (513,9588,0,0) ∨ k = (513,9590,0,0) ∨ k = (513,9590,1,0) ∨ k = (513,9590,2,0) ∨ k = (513,9590,4,0) ∨ k = (513,9590,5,0) ∨ k = (513,9590,6,0) ∨ k = (513,9590,7,0) ∨ k = (513,9590,8,0) ∨ k = (513,9590,11,0) ∨ k = (513,9590,14,0) ∨ k = (513,9590,15,0) ∨ k = (513,9590,16,0) ∨ k = (513,9590,17,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0513.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P513L9583S2O0.box = b := Option.some.inj (sourceP513L9583S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0043.rowP513L9583S2O0 p w inside
  · subst k
    have same : P513L9586S0O0.box = b := Option.some.inj (sourceP513L9586S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0043.rowP513L9586S0O0 p w inside
  · subst k
    have same : P513L9588S0O0.box = b := Option.some.inj (sourceP513L9588S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0043.rowP513L9588S0O0 p w inside
  · subst k
    have same : P513L9590S0O0.box = b := Option.some.inj (sourceP513L9590S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0043.rowP513L9590S0O0 p w inside
  · subst k
    have same : P513L9590S1O0.box = b := Option.some.inj (sourceP513L9590S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0043.rowP513L9590S1O0 p w inside
  · subst k
    have same : P513L9590S2O0.box = b := Option.some.inj (sourceP513L9590S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0043.rowP513L9590S2O0 p w inside
  · subst k
    have same : P513L9590S4O0.box = b := Option.some.inj (sourceP513L9590S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0043.rowP513L9590S4O0 p w inside
  · subst k
    have same : P513L9590S5O0.box = b := Option.some.inj (sourceP513L9590S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0043.rowP513L9590S5O0 p w inside
  · subst k
    have same : P513L9590S6O0.box = b := Option.some.inj (sourceP513L9590S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0043.rowP513L9590S6O0 p w inside
  · subst k
    have same : P513L9590S7O0.box = b := Option.some.inj (sourceP513L9590S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0043.rowP513L9590S7O0 p w inside
  · subst k
    have same : P513L9590S8O0.box = b := Option.some.inj (sourceP513L9590S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0043.rowP513L9590S8O0 p w inside
  · subst k
    have same : P513L9590S11O0.box = b := Option.some.inj (sourceP513L9590S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0043.rowP513L9590S11O0 p w inside
  · subst k
    have same : P513L9590S14O0.box = b := Option.some.inj (sourceP513L9590S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0043.rowP513L9590S14O0 p w inside
  · subst k
    have same : P513L9590S15O0.box = b := Option.some.inj (sourceP513L9590S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0043.rowP513L9590S15O0 p w inside
  · subst k
    have same : P513L9590S16O0.box = b := Option.some.inj (sourceP513L9590S16O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0043.rowP513L9590S16O0 p w inside
  · subst k
    have same : P513L9590S17O0.box = b := Option.some.inj (sourceP513L9590S17O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0043.rowP513L9590S17O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0513Block0043
