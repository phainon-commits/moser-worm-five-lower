import Cloud.Route.Crop.AppliedLinksPart0625Block0039
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0625Block0039
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((625,5602,3,0),P625L5602S3O0.box),((625,5679,2,0),P625L5679S2O0.box),((625,5679,6,0),P625L5679S6O0.box),((625,5804,6,0),P625L5804S6O0.box),((625,5804,10,0),P625L5804S10O0.box),((625,5806,7,0),P625L5806S7O0.box),((625,5816,6,0),P625L5816S6O0.box),((625,5817,2,0),P625L5817S2O0.box),((625,5817,3,0),P625L5817S3O0.box),((625,5817,7,0),P625L5817S7O0.box),((625,5825,3,0),P625L5825S3O0.box),((625,5831,0,0),P625L5831S0O0.box),((625,5831,10,0),P625L5831S10O0.box),((625,5831,11,0),P625L5831S11O0.box),((625,5831,12,0),P625L5831S12O0.box),((625,5831,13,0),P625L5831S13O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP625L5602S3O0 : source (625,5602,3,0) = some P625L5602S3O0.box := by decide +kernel
theorem sourceP625L5679S2O0 : source (625,5679,2,0) = some P625L5679S2O0.box := by decide +kernel
theorem sourceP625L5679S6O0 : source (625,5679,6,0) = some P625L5679S6O0.box := by decide +kernel
theorem sourceP625L5804S6O0 : source (625,5804,6,0) = some P625L5804S6O0.box := by decide +kernel
theorem sourceP625L5804S10O0 : source (625,5804,10,0) = some P625L5804S10O0.box := by decide +kernel
theorem sourceP625L5806S7O0 : source (625,5806,7,0) = some P625L5806S7O0.box := by decide +kernel
theorem sourceP625L5816S6O0 : source (625,5816,6,0) = some P625L5816S6O0.box := by decide +kernel
theorem sourceP625L5817S2O0 : source (625,5817,2,0) = some P625L5817S2O0.box := by decide +kernel
theorem sourceP625L5817S3O0 : source (625,5817,3,0) = some P625L5817S3O0.box := by decide +kernel
theorem sourceP625L5817S7O0 : source (625,5817,7,0) = some P625L5817S7O0.box := by decide +kernel
theorem sourceP625L5825S3O0 : source (625,5825,3,0) = some P625L5825S3O0.box := by decide +kernel
theorem sourceP625L5831S0O0 : source (625,5831,0,0) = some P625L5831S0O0.box := by decide +kernel
theorem sourceP625L5831S10O0 : source (625,5831,10,0) = some P625L5831S10O0.box := by decide +kernel
theorem sourceP625L5831S11O0 : source (625,5831,11,0) = some P625L5831S11O0.box := by decide +kernel
theorem sourceP625L5831S12O0 : source (625,5831,12,0) = some P625L5831S12O0.box := by decide +kernel
theorem sourceP625L5831S13O0 : source (625,5831,13,0) = some P625L5831S13O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (625,5602,3,0) ∨ k = (625,5679,2,0) ∨ k = (625,5679,6,0) ∨ k = (625,5804,6,0) ∨ k = (625,5804,10,0) ∨ k = (625,5806,7,0) ∨ k = (625,5816,6,0) ∨ k = (625,5817,2,0) ∨ k = (625,5817,3,0) ∨ k = (625,5817,7,0) ∨ k = (625,5825,3,0) ∨ k = (625,5831,0,0) ∨ k = (625,5831,10,0) ∨ k = (625,5831,11,0) ∨ k = (625,5831,12,0) ∨ k = (625,5831,13,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0625.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P625L5602S3O0.box = b := Option.some.inj (sourceP625L5602S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0039.rowP625L5602S3O0 p w inside
  · subst k
    have same : P625L5679S2O0.box = b := Option.some.inj (sourceP625L5679S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0039.rowP625L5679S2O0 p w inside
  · subst k
    have same : P625L5679S6O0.box = b := Option.some.inj (sourceP625L5679S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0039.rowP625L5679S6O0 p w inside
  · subst k
    have same : P625L5804S6O0.box = b := Option.some.inj (sourceP625L5804S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0039.rowP625L5804S6O0 p w inside
  · subst k
    have same : P625L5804S10O0.box = b := Option.some.inj (sourceP625L5804S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0039.rowP625L5804S10O0 p w inside
  · subst k
    have same : P625L5806S7O0.box = b := Option.some.inj (sourceP625L5806S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0039.rowP625L5806S7O0 p w inside
  · subst k
    have same : P625L5816S6O0.box = b := Option.some.inj (sourceP625L5816S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0039.rowP625L5816S6O0 p w inside
  · subst k
    have same : P625L5817S2O0.box = b := Option.some.inj (sourceP625L5817S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0039.rowP625L5817S2O0 p w inside
  · subst k
    have same : P625L5817S3O0.box = b := Option.some.inj (sourceP625L5817S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0039.rowP625L5817S3O0 p w inside
  · subst k
    have same : P625L5817S7O0.box = b := Option.some.inj (sourceP625L5817S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0039.rowP625L5817S7O0 p w inside
  · subst k
    have same : P625L5825S3O0.box = b := Option.some.inj (sourceP625L5825S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0039.rowP625L5825S3O0 p w inside
  · subst k
    have same : P625L5831S0O0.box = b := Option.some.inj (sourceP625L5831S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0039.rowP625L5831S0O0 p w inside
  · subst k
    have same : P625L5831S10O0.box = b := Option.some.inj (sourceP625L5831S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0039.rowP625L5831S10O0 p w inside
  · subst k
    have same : P625L5831S11O0.box = b := Option.some.inj (sourceP625L5831S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0039.rowP625L5831S11O0 p w inside
  · subst k
    have same : P625L5831S12O0.box = b := Option.some.inj (sourceP625L5831S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0039.rowP625L5831S12O0 p w inside
  · subst k
    have same : P625L5831S13O0.box = b := Option.some.inj (sourceP625L5831S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0039.rowP625L5831S13O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0625Block0039
