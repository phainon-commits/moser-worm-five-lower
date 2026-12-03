import Cloud.Route.Crop.AppliedLinksPart0513Block0046
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0513Block0046
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((513,9633,5,0),P513L9633S5O0.box),((513,9633,7,0),P513L9633S7O0.box),((513,9633,9,0),P513L9633S9O0.box),((513,9633,11,0),P513L9633S11O0.box),((513,9633,12,0),P513L9633S12O0.box),((513,9633,13,0),P513L9633S13O0.box),((513,9633,14,0),P513L9633S14O0.box),((513,9633,19,0),P513L9633S19O0.box),((513,9634,0,0),P513L9634S0O0.box),((513,9634,1,0),P513L9634S1O0.box),((513,9636,0,0),P513L9636S0O0.box),((513,9636,1,0),P513L9636S1O0.box),((513,9636,4,0),P513L9636S4O0.box),((513,9636,5,0),P513L9636S5O0.box),((513,9636,7,0),P513L9636S7O0.box),((513,9636,9,0),P513L9636S9O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP513L9633S5O0 : source (513,9633,5,0) = some P513L9633S5O0.box := by decide +kernel
theorem sourceP513L9633S7O0 : source (513,9633,7,0) = some P513L9633S7O0.box := by decide +kernel
theorem sourceP513L9633S9O0 : source (513,9633,9,0) = some P513L9633S9O0.box := by decide +kernel
theorem sourceP513L9633S11O0 : source (513,9633,11,0) = some P513L9633S11O0.box := by decide +kernel
theorem sourceP513L9633S12O0 : source (513,9633,12,0) = some P513L9633S12O0.box := by decide +kernel
theorem sourceP513L9633S13O0 : source (513,9633,13,0) = some P513L9633S13O0.box := by decide +kernel
theorem sourceP513L9633S14O0 : source (513,9633,14,0) = some P513L9633S14O0.box := by decide +kernel
theorem sourceP513L9633S19O0 : source (513,9633,19,0) = some P513L9633S19O0.box := by decide +kernel
theorem sourceP513L9634S0O0 : source (513,9634,0,0) = some P513L9634S0O0.box := by decide +kernel
theorem sourceP513L9634S1O0 : source (513,9634,1,0) = some P513L9634S1O0.box := by decide +kernel
theorem sourceP513L9636S0O0 : source (513,9636,0,0) = some P513L9636S0O0.box := by decide +kernel
theorem sourceP513L9636S1O0 : source (513,9636,1,0) = some P513L9636S1O0.box := by decide +kernel
theorem sourceP513L9636S4O0 : source (513,9636,4,0) = some P513L9636S4O0.box := by decide +kernel
theorem sourceP513L9636S5O0 : source (513,9636,5,0) = some P513L9636S5O0.box := by decide +kernel
theorem sourceP513L9636S7O0 : source (513,9636,7,0) = some P513L9636S7O0.box := by decide +kernel
theorem sourceP513L9636S9O0 : source (513,9636,9,0) = some P513L9636S9O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (513,9633,5,0) ∨ k = (513,9633,7,0) ∨ k = (513,9633,9,0) ∨ k = (513,9633,11,0) ∨ k = (513,9633,12,0) ∨ k = (513,9633,13,0) ∨ k = (513,9633,14,0) ∨ k = (513,9633,19,0) ∨ k = (513,9634,0,0) ∨ k = (513,9634,1,0) ∨ k = (513,9636,0,0) ∨ k = (513,9636,1,0) ∨ k = (513,9636,4,0) ∨ k = (513,9636,5,0) ∨ k = (513,9636,7,0) ∨ k = (513,9636,9,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0513.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P513L9633S5O0.box = b := Option.some.inj (sourceP513L9633S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0046.rowP513L9633S5O0 p w inside
  · subst k
    have same : P513L9633S7O0.box = b := Option.some.inj (sourceP513L9633S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0046.rowP513L9633S7O0 p w inside
  · subst k
    have same : P513L9633S9O0.box = b := Option.some.inj (sourceP513L9633S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0046.rowP513L9633S9O0 p w inside
  · subst k
    have same : P513L9633S11O0.box = b := Option.some.inj (sourceP513L9633S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0046.rowP513L9633S11O0 p w inside
  · subst k
    have same : P513L9633S12O0.box = b := Option.some.inj (sourceP513L9633S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0046.rowP513L9633S12O0 p w inside
  · subst k
    have same : P513L9633S13O0.box = b := Option.some.inj (sourceP513L9633S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0046.rowP513L9633S13O0 p w inside
  · subst k
    have same : P513L9633S14O0.box = b := Option.some.inj (sourceP513L9633S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0046.rowP513L9633S14O0 p w inside
  · subst k
    have same : P513L9633S19O0.box = b := Option.some.inj (sourceP513L9633S19O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0046.rowP513L9633S19O0 p w inside
  · subst k
    have same : P513L9634S0O0.box = b := Option.some.inj (sourceP513L9634S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0046.rowP513L9634S0O0 p w inside
  · subst k
    have same : P513L9634S1O0.box = b := Option.some.inj (sourceP513L9634S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0046.rowP513L9634S1O0 p w inside
  · subst k
    have same : P513L9636S0O0.box = b := Option.some.inj (sourceP513L9636S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0046.rowP513L9636S0O0 p w inside
  · subst k
    have same : P513L9636S1O0.box = b := Option.some.inj (sourceP513L9636S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0046.rowP513L9636S1O0 p w inside
  · subst k
    have same : P513L9636S4O0.box = b := Option.some.inj (sourceP513L9636S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0046.rowP513L9636S4O0 p w inside
  · subst k
    have same : P513L9636S5O0.box = b := Option.some.inj (sourceP513L9636S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0046.rowP513L9636S5O0 p w inside
  · subst k
    have same : P513L9636S7O0.box = b := Option.some.inj (sourceP513L9636S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0046.rowP513L9636S7O0 p w inside
  · subst k
    have same : P513L9636S9O0.box = b := Option.some.inj (sourceP513L9636S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0046.rowP513L9636S9O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0513Block0046
