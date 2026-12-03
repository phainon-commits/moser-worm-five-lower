import Cloud.Route.Crop.AppliedLinksPart0643Block0006
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0643Block0006
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((643,3748,9,0),P643L3748S9O0.box),((643,3749,0,0),P643L3749S0O0.box),((643,3749,1,0),P643L3749S1O0.box),((643,3749,4,0),P643L3749S4O0.box),((643,3749,6,0),P643L3749S6O0.box),((643,3749,7,0),P643L3749S7O0.box),((643,3749,8,0),P643L3749S8O0.box),((643,3749,9,0),P643L3749S9O0.box),((643,3749,11,0),P643L3749S11O0.box),((643,3749,12,0),P643L3749S12O0.box),((643,3753,0,0),P643L3753S0O0.box),((643,3770,3,0),P643L3770S3O0.box),((643,3770,5,0),P643L3770S5O0.box),((643,3770,7,0),P643L3770S7O0.box),((643,3770,9,0),P643L3770S9O0.box),((643,3804,1,0),P643L3804S1O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP643L3748S9O0 : source (643,3748,9,0) = some P643L3748S9O0.box := by decide +kernel
theorem sourceP643L3749S0O0 : source (643,3749,0,0) = some P643L3749S0O0.box := by decide +kernel
theorem sourceP643L3749S1O0 : source (643,3749,1,0) = some P643L3749S1O0.box := by decide +kernel
theorem sourceP643L3749S4O0 : source (643,3749,4,0) = some P643L3749S4O0.box := by decide +kernel
theorem sourceP643L3749S6O0 : source (643,3749,6,0) = some P643L3749S6O0.box := by decide +kernel
theorem sourceP643L3749S7O0 : source (643,3749,7,0) = some P643L3749S7O0.box := by decide +kernel
theorem sourceP643L3749S8O0 : source (643,3749,8,0) = some P643L3749S8O0.box := by decide +kernel
theorem sourceP643L3749S9O0 : source (643,3749,9,0) = some P643L3749S9O0.box := by decide +kernel
theorem sourceP643L3749S11O0 : source (643,3749,11,0) = some P643L3749S11O0.box := by decide +kernel
theorem sourceP643L3749S12O0 : source (643,3749,12,0) = some P643L3749S12O0.box := by decide +kernel
theorem sourceP643L3753S0O0 : source (643,3753,0,0) = some P643L3753S0O0.box := by decide +kernel
theorem sourceP643L3770S3O0 : source (643,3770,3,0) = some P643L3770S3O0.box := by decide +kernel
theorem sourceP643L3770S5O0 : source (643,3770,5,0) = some P643L3770S5O0.box := by decide +kernel
theorem sourceP643L3770S7O0 : source (643,3770,7,0) = some P643L3770S7O0.box := by decide +kernel
theorem sourceP643L3770S9O0 : source (643,3770,9,0) = some P643L3770S9O0.box := by decide +kernel
theorem sourceP643L3804S1O0 : source (643,3804,1,0) = some P643L3804S1O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (643,3748,9,0) ∨ k = (643,3749,0,0) ∨ k = (643,3749,1,0) ∨ k = (643,3749,4,0) ∨ k = (643,3749,6,0) ∨ k = (643,3749,7,0) ∨ k = (643,3749,8,0) ∨ k = (643,3749,9,0) ∨ k = (643,3749,11,0) ∨ k = (643,3749,12,0) ∨ k = (643,3753,0,0) ∨ k = (643,3770,3,0) ∨ k = (643,3770,5,0) ∨ k = (643,3770,7,0) ∨ k = (643,3770,9,0) ∨ k = (643,3804,1,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0643.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P643L3748S9O0.box = b := Option.some.inj (sourceP643L3748S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0006.rowP643L3748S9O0 p w inside
  · subst k
    have same : P643L3749S0O0.box = b := Option.some.inj (sourceP643L3749S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0006.rowP643L3749S0O0 p w inside
  · subst k
    have same : P643L3749S1O0.box = b := Option.some.inj (sourceP643L3749S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0006.rowP643L3749S1O0 p w inside
  · subst k
    have same : P643L3749S4O0.box = b := Option.some.inj (sourceP643L3749S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0006.rowP643L3749S4O0 p w inside
  · subst k
    have same : P643L3749S6O0.box = b := Option.some.inj (sourceP643L3749S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0006.rowP643L3749S6O0 p w inside
  · subst k
    have same : P643L3749S7O0.box = b := Option.some.inj (sourceP643L3749S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0006.rowP643L3749S7O0 p w inside
  · subst k
    have same : P643L3749S8O0.box = b := Option.some.inj (sourceP643L3749S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0006.rowP643L3749S8O0 p w inside
  · subst k
    have same : P643L3749S9O0.box = b := Option.some.inj (sourceP643L3749S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0006.rowP643L3749S9O0 p w inside
  · subst k
    have same : P643L3749S11O0.box = b := Option.some.inj (sourceP643L3749S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0006.rowP643L3749S11O0 p w inside
  · subst k
    have same : P643L3749S12O0.box = b := Option.some.inj (sourceP643L3749S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0006.rowP643L3749S12O0 p w inside
  · subst k
    have same : P643L3753S0O0.box = b := Option.some.inj (sourceP643L3753S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0006.rowP643L3753S0O0 p w inside
  · subst k
    have same : P643L3770S3O0.box = b := Option.some.inj (sourceP643L3770S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0006.rowP643L3770S3O0 p w inside
  · subst k
    have same : P643L3770S5O0.box = b := Option.some.inj (sourceP643L3770S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0006.rowP643L3770S5O0 p w inside
  · subst k
    have same : P643L3770S7O0.box = b := Option.some.inj (sourceP643L3770S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0006.rowP643L3770S7O0 p w inside
  · subst k
    have same : P643L3770S9O0.box = b := Option.some.inj (sourceP643L3770S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0006.rowP643L3770S9O0 p w inside
  · subst k
    have same : P643L3804S1O0.box = b := Option.some.inj (sourceP643L3804S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0006.rowP643L3804S1O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0643Block0006
