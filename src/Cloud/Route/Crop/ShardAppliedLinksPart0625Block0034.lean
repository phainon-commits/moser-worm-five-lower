import Cloud.Route.Crop.AppliedLinksPart0625Block0034
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0625Block0034
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((625,5190,0,0),P625L5190S0O0.box),((625,5190,1,0),P625L5190S1O0.box),((625,5190,2,0),P625L5190S2O0.box),((625,5190,3,0),P625L5190S3O0.box),((625,5190,4,0),P625L5190S4O0.box),((625,5190,5,0),P625L5190S5O0.box),((625,5190,6,0),P625L5190S6O0.box),((625,5190,7,0),P625L5190S7O0.box),((625,5193,3,0),P625L5193S3O0.box),((625,5195,2,0),P625L5195S2O0.box),((625,5195,10,0),P625L5195S10O0.box),((625,5197,3,0),P625L5197S3O0.box),((625,5197,9,0),P625L5197S9O0.box),((625,5205,0,0),P625L5205S0O0.box),((625,5205,1,0),P625L5205S1O0.box),((625,5205,2,0),P625L5205S2O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP625L5190S0O0 : source (625,5190,0,0) = some P625L5190S0O0.box := by decide +kernel
theorem sourceP625L5190S1O0 : source (625,5190,1,0) = some P625L5190S1O0.box := by decide +kernel
theorem sourceP625L5190S2O0 : source (625,5190,2,0) = some P625L5190S2O0.box := by decide +kernel
theorem sourceP625L5190S3O0 : source (625,5190,3,0) = some P625L5190S3O0.box := by decide +kernel
theorem sourceP625L5190S4O0 : source (625,5190,4,0) = some P625L5190S4O0.box := by decide +kernel
theorem sourceP625L5190S5O0 : source (625,5190,5,0) = some P625L5190S5O0.box := by decide +kernel
theorem sourceP625L5190S6O0 : source (625,5190,6,0) = some P625L5190S6O0.box := by decide +kernel
theorem sourceP625L5190S7O0 : source (625,5190,7,0) = some P625L5190S7O0.box := by decide +kernel
theorem sourceP625L5193S3O0 : source (625,5193,3,0) = some P625L5193S3O0.box := by decide +kernel
theorem sourceP625L5195S2O0 : source (625,5195,2,0) = some P625L5195S2O0.box := by decide +kernel
theorem sourceP625L5195S10O0 : source (625,5195,10,0) = some P625L5195S10O0.box := by decide +kernel
theorem sourceP625L5197S3O0 : source (625,5197,3,0) = some P625L5197S3O0.box := by decide +kernel
theorem sourceP625L5197S9O0 : source (625,5197,9,0) = some P625L5197S9O0.box := by decide +kernel
theorem sourceP625L5205S0O0 : source (625,5205,0,0) = some P625L5205S0O0.box := by decide +kernel
theorem sourceP625L5205S1O0 : source (625,5205,1,0) = some P625L5205S1O0.box := by decide +kernel
theorem sourceP625L5205S2O0 : source (625,5205,2,0) = some P625L5205S2O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (625,5190,0,0) ∨ k = (625,5190,1,0) ∨ k = (625,5190,2,0) ∨ k = (625,5190,3,0) ∨ k = (625,5190,4,0) ∨ k = (625,5190,5,0) ∨ k = (625,5190,6,0) ∨ k = (625,5190,7,0) ∨ k = (625,5193,3,0) ∨ k = (625,5195,2,0) ∨ k = (625,5195,10,0) ∨ k = (625,5197,3,0) ∨ k = (625,5197,9,0) ∨ k = (625,5205,0,0) ∨ k = (625,5205,1,0) ∨ k = (625,5205,2,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0625.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P625L5190S0O0.box = b := Option.some.inj (sourceP625L5190S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0034.rowP625L5190S0O0 p w inside
  · subst k
    have same : P625L5190S1O0.box = b := Option.some.inj (sourceP625L5190S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0034.rowP625L5190S1O0 p w inside
  · subst k
    have same : P625L5190S2O0.box = b := Option.some.inj (sourceP625L5190S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0034.rowP625L5190S2O0 p w inside
  · subst k
    have same : P625L5190S3O0.box = b := Option.some.inj (sourceP625L5190S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0034.rowP625L5190S3O0 p w inside
  · subst k
    have same : P625L5190S4O0.box = b := Option.some.inj (sourceP625L5190S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0034.rowP625L5190S4O0 p w inside
  · subst k
    have same : P625L5190S5O0.box = b := Option.some.inj (sourceP625L5190S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0034.rowP625L5190S5O0 p w inside
  · subst k
    have same : P625L5190S6O0.box = b := Option.some.inj (sourceP625L5190S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0034.rowP625L5190S6O0 p w inside
  · subst k
    have same : P625L5190S7O0.box = b := Option.some.inj (sourceP625L5190S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0034.rowP625L5190S7O0 p w inside
  · subst k
    have same : P625L5193S3O0.box = b := Option.some.inj (sourceP625L5193S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0034.rowP625L5193S3O0 p w inside
  · subst k
    have same : P625L5195S2O0.box = b := Option.some.inj (sourceP625L5195S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0034.rowP625L5195S2O0 p w inside
  · subst k
    have same : P625L5195S10O0.box = b := Option.some.inj (sourceP625L5195S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0034.rowP625L5195S10O0 p w inside
  · subst k
    have same : P625L5197S3O0.box = b := Option.some.inj (sourceP625L5197S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0034.rowP625L5197S3O0 p w inside
  · subst k
    have same : P625L5197S9O0.box = b := Option.some.inj (sourceP625L5197S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0034.rowP625L5197S9O0 p w inside
  · subst k
    have same : P625L5205S0O0.box = b := Option.some.inj (sourceP625L5205S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0034.rowP625L5205S0O0 p w inside
  · subst k
    have same : P625L5205S1O0.box = b := Option.some.inj (sourceP625L5205S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0034.rowP625L5205S1O0 p w inside
  · subst k
    have same : P625L5205S2O0.box = b := Option.some.inj (sourceP625L5205S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0034.rowP625L5205S2O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0625Block0034
