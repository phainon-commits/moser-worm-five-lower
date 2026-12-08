import Cloud.Route.Crop.AppliedLinksPart0513Block0040
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0513Block0040
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((513,8554,8,0),P513L8554S8O0.box),((513,8554,9,0),P513L8554S9O0.box),((513,8554,10,0),P513L8554S10O0.box),((513,8554,11,0),P513L8554S11O0.box),((513,8554,12,0),P513L8554S12O0.box),((513,8554,13,0),P513L8554S13O0.box),((513,8554,14,0),P513L8554S14O0.box),((513,8554,15,0),P513L8554S15O0.box),((513,8563,5,0),P513L8563S5O0.box),((513,8563,7,0),P513L8563S7O0.box),((513,8567,0,0),P513L8567S0O0.box),((513,8568,6,0),P513L8568S6O0.box),((513,8637,8,0),P513L8637S8O0.box),((513,8697,1,0),P513L8697S1O0.box),((513,8773,0,0),P513L8773S0O0.box),((513,8773,1,0),P513L8773S1O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP513L8554S8O0 : source (513,8554,8,0) = some P513L8554S8O0.box := by decide +kernel
theorem sourceP513L8554S9O0 : source (513,8554,9,0) = some P513L8554S9O0.box := by decide +kernel
theorem sourceP513L8554S10O0 : source (513,8554,10,0) = some P513L8554S10O0.box := by decide +kernel
theorem sourceP513L8554S11O0 : source (513,8554,11,0) = some P513L8554S11O0.box := by decide +kernel
theorem sourceP513L8554S12O0 : source (513,8554,12,0) = some P513L8554S12O0.box := by decide +kernel
theorem sourceP513L8554S13O0 : source (513,8554,13,0) = some P513L8554S13O0.box := by decide +kernel
theorem sourceP513L8554S14O0 : source (513,8554,14,0) = some P513L8554S14O0.box := by decide +kernel
theorem sourceP513L8554S15O0 : source (513,8554,15,0) = some P513L8554S15O0.box := by decide +kernel
theorem sourceP513L8563S5O0 : source (513,8563,5,0) = some P513L8563S5O0.box := by decide +kernel
theorem sourceP513L8563S7O0 : source (513,8563,7,0) = some P513L8563S7O0.box := by decide +kernel
theorem sourceP513L8567S0O0 : source (513,8567,0,0) = some P513L8567S0O0.box := by decide +kernel
theorem sourceP513L8568S6O0 : source (513,8568,6,0) = some P513L8568S6O0.box := by decide +kernel
theorem sourceP513L8637S8O0 : source (513,8637,8,0) = some P513L8637S8O0.box := by decide +kernel
theorem sourceP513L8697S1O0 : source (513,8697,1,0) = some P513L8697S1O0.box := by decide +kernel
theorem sourceP513L8773S0O0 : source (513,8773,0,0) = some P513L8773S0O0.box := by decide +kernel
theorem sourceP513L8773S1O0 : source (513,8773,1,0) = some P513L8773S1O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (513,8554,8,0) ∨ k = (513,8554,9,0) ∨ k = (513,8554,10,0) ∨ k = (513,8554,11,0) ∨ k = (513,8554,12,0) ∨ k = (513,8554,13,0) ∨ k = (513,8554,14,0) ∨ k = (513,8554,15,0) ∨ k = (513,8563,5,0) ∨ k = (513,8563,7,0) ∨ k = (513,8567,0,0) ∨ k = (513,8568,6,0) ∨ k = (513,8637,8,0) ∨ k = (513,8697,1,0) ∨ k = (513,8773,0,0) ∨ k = (513,8773,1,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0513.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P513L8554S8O0.box = b := Option.some.inj (sourceP513L8554S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0040.rowP513L8554S8O0 p w inside
  · subst k
    have same : P513L8554S9O0.box = b := Option.some.inj (sourceP513L8554S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0040.rowP513L8554S9O0 p w inside
  · subst k
    have same : P513L8554S10O0.box = b := Option.some.inj (sourceP513L8554S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0040.rowP513L8554S10O0 p w inside
  · subst k
    have same : P513L8554S11O0.box = b := Option.some.inj (sourceP513L8554S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0040.rowP513L8554S11O0 p w inside
  · subst k
    have same : P513L8554S12O0.box = b := Option.some.inj (sourceP513L8554S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0040.rowP513L8554S12O0 p w inside
  · subst k
    have same : P513L8554S13O0.box = b := Option.some.inj (sourceP513L8554S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0040.rowP513L8554S13O0 p w inside
  · subst k
    have same : P513L8554S14O0.box = b := Option.some.inj (sourceP513L8554S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0040.rowP513L8554S14O0 p w inside
  · subst k
    have same : P513L8554S15O0.box = b := Option.some.inj (sourceP513L8554S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0040.rowP513L8554S15O0 p w inside
  · subst k
    have same : P513L8563S5O0.box = b := Option.some.inj (sourceP513L8563S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0040.rowP513L8563S5O0 p w inside
  · subst k
    have same : P513L8563S7O0.box = b := Option.some.inj (sourceP513L8563S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0040.rowP513L8563S7O0 p w inside
  · subst k
    have same : P513L8567S0O0.box = b := Option.some.inj (sourceP513L8567S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0040.rowP513L8567S0O0 p w inside
  · subst k
    have same : P513L8568S6O0.box = b := Option.some.inj (sourceP513L8568S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0040.rowP513L8568S6O0 p w inside
  · subst k
    have same : P513L8637S8O0.box = b := Option.some.inj (sourceP513L8637S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0040.rowP513L8637S8O0 p w inside
  · subst k
    have same : P513L8697S1O0.box = b := Option.some.inj (sourceP513L8697S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0040.rowP513L8697S1O0 p w inside
  · subst k
    have same : P513L8773S0O0.box = b := Option.some.inj (sourceP513L8773S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0040.rowP513L8773S0O0 p w inside
  · subst k
    have same : P513L8773S1O0.box = b := Option.some.inj (sourceP513L8773S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0513Block0040.rowP513L8773S1O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0513Block0040
