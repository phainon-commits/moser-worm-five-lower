import Cloud.Route.Crop.AppliedLinksPart0270Block0035
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0270Block0035
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((270,8560,7,0),P270L8560S7O0.box),((270,8560,8,0),P270L8560S8O0.box),((270,8560,9,0),P270L8560S9O0.box),((270,8560,11,0),P270L8560S11O0.box),((270,8560,12,0),P270L8560S12O0.box),((270,8560,13,0),P270L8560S13O0.box),((270,8560,14,0),P270L8560S14O0.box),((270,8560,15,0),P270L8560S15O0.box),((270,8560,19,0),P270L8560S19O0.box),((270,8560,20,0),P270L8560S20O0.box),((270,8561,0,0),P270L8561S0O0.box),((270,8561,1,0),P270L8561S1O0.box),((270,8563,3,0),P270L8563S3O0.box),((270,8563,7,0),P270L8563S7O0.box),((270,8563,8,0),P270L8563S8O0.box),((270,8563,13,0),P270L8563S13O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP270L8560S7O0 : source (270,8560,7,0) = some P270L8560S7O0.box := by decide +kernel
theorem sourceP270L8560S8O0 : source (270,8560,8,0) = some P270L8560S8O0.box := by decide +kernel
theorem sourceP270L8560S9O0 : source (270,8560,9,0) = some P270L8560S9O0.box := by decide +kernel
theorem sourceP270L8560S11O0 : source (270,8560,11,0) = some P270L8560S11O0.box := by decide +kernel
theorem sourceP270L8560S12O0 : source (270,8560,12,0) = some P270L8560S12O0.box := by decide +kernel
theorem sourceP270L8560S13O0 : source (270,8560,13,0) = some P270L8560S13O0.box := by decide +kernel
theorem sourceP270L8560S14O0 : source (270,8560,14,0) = some P270L8560S14O0.box := by decide +kernel
theorem sourceP270L8560S15O0 : source (270,8560,15,0) = some P270L8560S15O0.box := by decide +kernel
theorem sourceP270L8560S19O0 : source (270,8560,19,0) = some P270L8560S19O0.box := by decide +kernel
theorem sourceP270L8560S20O0 : source (270,8560,20,0) = some P270L8560S20O0.box := by decide +kernel
theorem sourceP270L8561S0O0 : source (270,8561,0,0) = some P270L8561S0O0.box := by decide +kernel
theorem sourceP270L8561S1O0 : source (270,8561,1,0) = some P270L8561S1O0.box := by decide +kernel
theorem sourceP270L8563S3O0 : source (270,8563,3,0) = some P270L8563S3O0.box := by decide +kernel
theorem sourceP270L8563S7O0 : source (270,8563,7,0) = some P270L8563S7O0.box := by decide +kernel
theorem sourceP270L8563S8O0 : source (270,8563,8,0) = some P270L8563S8O0.box := by decide +kernel
theorem sourceP270L8563S13O0 : source (270,8563,13,0) = some P270L8563S13O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (270,8560,7,0) ∨ k = (270,8560,8,0) ∨ k = (270,8560,9,0) ∨ k = (270,8560,11,0) ∨ k = (270,8560,12,0) ∨ k = (270,8560,13,0) ∨ k = (270,8560,14,0) ∨ k = (270,8560,15,0) ∨ k = (270,8560,19,0) ∨ k = (270,8560,20,0) ∨ k = (270,8561,0,0) ∨ k = (270,8561,1,0) ∨ k = (270,8563,3,0) ∨ k = (270,8563,7,0) ∨ k = (270,8563,8,0) ∨ k = (270,8563,13,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0270.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P270L8560S7O0.box = b := Option.some.inj (sourceP270L8560S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0035.rowP270L8560S7O0 p w inside
  · subst k
    have same : P270L8560S8O0.box = b := Option.some.inj (sourceP270L8560S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0035.rowP270L8560S8O0 p w inside
  · subst k
    have same : P270L8560S9O0.box = b := Option.some.inj (sourceP270L8560S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0035.rowP270L8560S9O0 p w inside
  · subst k
    have same : P270L8560S11O0.box = b := Option.some.inj (sourceP270L8560S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0035.rowP270L8560S11O0 p w inside
  · subst k
    have same : P270L8560S12O0.box = b := Option.some.inj (sourceP270L8560S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0035.rowP270L8560S12O0 p w inside
  · subst k
    have same : P270L8560S13O0.box = b := Option.some.inj (sourceP270L8560S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0035.rowP270L8560S13O0 p w inside
  · subst k
    have same : P270L8560S14O0.box = b := Option.some.inj (sourceP270L8560S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0035.rowP270L8560S14O0 p w inside
  · subst k
    have same : P270L8560S15O0.box = b := Option.some.inj (sourceP270L8560S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0035.rowP270L8560S15O0 p w inside
  · subst k
    have same : P270L8560S19O0.box = b := Option.some.inj (sourceP270L8560S19O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0035.rowP270L8560S19O0 p w inside
  · subst k
    have same : P270L8560S20O0.box = b := Option.some.inj (sourceP270L8560S20O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0035.rowP270L8560S20O0 p w inside
  · subst k
    have same : P270L8561S0O0.box = b := Option.some.inj (sourceP270L8561S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0035.rowP270L8561S0O0 p w inside
  · subst k
    have same : P270L8561S1O0.box = b := Option.some.inj (sourceP270L8561S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0035.rowP270L8561S1O0 p w inside
  · subst k
    have same : P270L8563S3O0.box = b := Option.some.inj (sourceP270L8563S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0035.rowP270L8563S3O0 p w inside
  · subst k
    have same : P270L8563S7O0.box = b := Option.some.inj (sourceP270L8563S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0035.rowP270L8563S7O0 p w inside
  · subst k
    have same : P270L8563S8O0.box = b := Option.some.inj (sourceP270L8563S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0035.rowP270L8563S8O0 p w inside
  · subst k
    have same : P270L8563S13O0.box = b := Option.some.inj (sourceP270L8563S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0270Block0035.rowP270L8563S13O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0270Block0035
