import Cloud.Route.Crop.AppliedLinksPart0625Block0035
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0625Block0035
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((625,5214,0,0),P625L5214S0O0.box),((625,5214,1,0),P625L5214S1O0.box),((625,5214,2,0),P625L5214S2O0.box),((625,5214,3,0),P625L5214S3O0.box),((625,5214,4,0),P625L5214S4O0.box),((625,5214,5,0),P625L5214S5O0.box),((625,5214,6,0),P625L5214S6O0.box),((625,5214,7,0),P625L5214S7O0.box),((625,5214,8,0),P625L5214S8O0.box),((625,5214,9,0),P625L5214S9O0.box),((625,5214,10,0),P625L5214S10O0.box),((625,5214,11,0),P625L5214S11O0.box),((625,5214,12,0),P625L5214S12O0.box),((625,5214,13,0),P625L5214S13O0.box),((625,5215,0,0),P625L5215S0O0.box),((625,5215,1,0),P625L5215S1O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP625L5214S0O0 : source (625,5214,0,0) = some P625L5214S0O0.box := by decide +kernel
theorem sourceP625L5214S1O0 : source (625,5214,1,0) = some P625L5214S1O0.box := by decide +kernel
theorem sourceP625L5214S2O0 : source (625,5214,2,0) = some P625L5214S2O0.box := by decide +kernel
theorem sourceP625L5214S3O0 : source (625,5214,3,0) = some P625L5214S3O0.box := by decide +kernel
theorem sourceP625L5214S4O0 : source (625,5214,4,0) = some P625L5214S4O0.box := by decide +kernel
theorem sourceP625L5214S5O0 : source (625,5214,5,0) = some P625L5214S5O0.box := by decide +kernel
theorem sourceP625L5214S6O0 : source (625,5214,6,0) = some P625L5214S6O0.box := by decide +kernel
theorem sourceP625L5214S7O0 : source (625,5214,7,0) = some P625L5214S7O0.box := by decide +kernel
theorem sourceP625L5214S8O0 : source (625,5214,8,0) = some P625L5214S8O0.box := by decide +kernel
theorem sourceP625L5214S9O0 : source (625,5214,9,0) = some P625L5214S9O0.box := by decide +kernel
theorem sourceP625L5214S10O0 : source (625,5214,10,0) = some P625L5214S10O0.box := by decide +kernel
theorem sourceP625L5214S11O0 : source (625,5214,11,0) = some P625L5214S11O0.box := by decide +kernel
theorem sourceP625L5214S12O0 : source (625,5214,12,0) = some P625L5214S12O0.box := by decide +kernel
theorem sourceP625L5214S13O0 : source (625,5214,13,0) = some P625L5214S13O0.box := by decide +kernel
theorem sourceP625L5215S0O0 : source (625,5215,0,0) = some P625L5215S0O0.box := by decide +kernel
theorem sourceP625L5215S1O0 : source (625,5215,1,0) = some P625L5215S1O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (625,5214,0,0) ∨ k = (625,5214,1,0) ∨ k = (625,5214,2,0) ∨ k = (625,5214,3,0) ∨ k = (625,5214,4,0) ∨ k = (625,5214,5,0) ∨ k = (625,5214,6,0) ∨ k = (625,5214,7,0) ∨ k = (625,5214,8,0) ∨ k = (625,5214,9,0) ∨ k = (625,5214,10,0) ∨ k = (625,5214,11,0) ∨ k = (625,5214,12,0) ∨ k = (625,5214,13,0) ∨ k = (625,5215,0,0) ∨ k = (625,5215,1,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0625.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P625L5214S0O0.box = b := Option.some.inj (sourceP625L5214S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0035.rowP625L5214S0O0 p w inside
  · subst k
    have same : P625L5214S1O0.box = b := Option.some.inj (sourceP625L5214S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0035.rowP625L5214S1O0 p w inside
  · subst k
    have same : P625L5214S2O0.box = b := Option.some.inj (sourceP625L5214S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0035.rowP625L5214S2O0 p w inside
  · subst k
    have same : P625L5214S3O0.box = b := Option.some.inj (sourceP625L5214S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0035.rowP625L5214S3O0 p w inside
  · subst k
    have same : P625L5214S4O0.box = b := Option.some.inj (sourceP625L5214S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0035.rowP625L5214S4O0 p w inside
  · subst k
    have same : P625L5214S5O0.box = b := Option.some.inj (sourceP625L5214S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0035.rowP625L5214S5O0 p w inside
  · subst k
    have same : P625L5214S6O0.box = b := Option.some.inj (sourceP625L5214S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0035.rowP625L5214S6O0 p w inside
  · subst k
    have same : P625L5214S7O0.box = b := Option.some.inj (sourceP625L5214S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0035.rowP625L5214S7O0 p w inside
  · subst k
    have same : P625L5214S8O0.box = b := Option.some.inj (sourceP625L5214S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0035.rowP625L5214S8O0 p w inside
  · subst k
    have same : P625L5214S9O0.box = b := Option.some.inj (sourceP625L5214S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0035.rowP625L5214S9O0 p w inside
  · subst k
    have same : P625L5214S10O0.box = b := Option.some.inj (sourceP625L5214S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0035.rowP625L5214S10O0 p w inside
  · subst k
    have same : P625L5214S11O0.box = b := Option.some.inj (sourceP625L5214S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0035.rowP625L5214S11O0 p w inside
  · subst k
    have same : P625L5214S12O0.box = b := Option.some.inj (sourceP625L5214S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0035.rowP625L5214S12O0 p w inside
  · subst k
    have same : P625L5214S13O0.box = b := Option.some.inj (sourceP625L5214S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0035.rowP625L5214S13O0 p w inside
  · subst k
    have same : P625L5215S0O0.box = b := Option.some.inj (sourceP625L5215S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0035.rowP625L5215S0O0 p w inside
  · subst k
    have same : P625L5215S1O0.box = b := Option.some.inj (sourceP625L5215S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0035.rowP625L5215S1O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0625Block0035
