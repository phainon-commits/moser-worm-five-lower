import Cloud.Route.Crop.AppliedLinksPart0625Block0044
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0625Block0044
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((625,6487,10,0),P625L6487S10O0.box),((625,6487,13,0),P625L6487S13O0.box),((625,6499,6,0),P625L6499S6O0.box),((625,6500,2,0),P625L6500S2O0.box),((625,6505,3,0),P625L6505S3O0.box),((625,6547,3,0),P625L6547S3O0.box),((625,6563,4,0),P625L6563S4O0.box),((625,6564,5,0),P625L6564S5O0.box),((625,6564,13,0),P625L6564S13O0.box),((625,6595,3,0),P625L6595S3O0.box),((625,6679,2,0),P625L6679S2O0.box),((625,6680,2,0),P625L6680S2O0.box),((625,6728,1,0),P625L6728S1O0.box),((625,6735,1,0),P625L6735S1O0.box),((625,6735,2,0),P625L6735S2O0.box),((625,6738,1,0),P625L6738S1O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP625L6487S10O0 : source (625,6487,10,0) = some P625L6487S10O0.box := by decide +kernel
theorem sourceP625L6487S13O0 : source (625,6487,13,0) = some P625L6487S13O0.box := by decide +kernel
theorem sourceP625L6499S6O0 : source (625,6499,6,0) = some P625L6499S6O0.box := by decide +kernel
theorem sourceP625L6500S2O0 : source (625,6500,2,0) = some P625L6500S2O0.box := by decide +kernel
theorem sourceP625L6505S3O0 : source (625,6505,3,0) = some P625L6505S3O0.box := by decide +kernel
theorem sourceP625L6547S3O0 : source (625,6547,3,0) = some P625L6547S3O0.box := by decide +kernel
theorem sourceP625L6563S4O0 : source (625,6563,4,0) = some P625L6563S4O0.box := by decide +kernel
theorem sourceP625L6564S5O0 : source (625,6564,5,0) = some P625L6564S5O0.box := by decide +kernel
theorem sourceP625L6564S13O0 : source (625,6564,13,0) = some P625L6564S13O0.box := by decide +kernel
theorem sourceP625L6595S3O0 : source (625,6595,3,0) = some P625L6595S3O0.box := by decide +kernel
theorem sourceP625L6679S2O0 : source (625,6679,2,0) = some P625L6679S2O0.box := by decide +kernel
theorem sourceP625L6680S2O0 : source (625,6680,2,0) = some P625L6680S2O0.box := by decide +kernel
theorem sourceP625L6728S1O0 : source (625,6728,1,0) = some P625L6728S1O0.box := by decide +kernel
theorem sourceP625L6735S1O0 : source (625,6735,1,0) = some P625L6735S1O0.box := by decide +kernel
theorem sourceP625L6735S2O0 : source (625,6735,2,0) = some P625L6735S2O0.box := by decide +kernel
theorem sourceP625L6738S1O0 : source (625,6738,1,0) = some P625L6738S1O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (625,6487,10,0) ∨ k = (625,6487,13,0) ∨ k = (625,6499,6,0) ∨ k = (625,6500,2,0) ∨ k = (625,6505,3,0) ∨ k = (625,6547,3,0) ∨ k = (625,6563,4,0) ∨ k = (625,6564,5,0) ∨ k = (625,6564,13,0) ∨ k = (625,6595,3,0) ∨ k = (625,6679,2,0) ∨ k = (625,6680,2,0) ∨ k = (625,6728,1,0) ∨ k = (625,6735,1,0) ∨ k = (625,6735,2,0) ∨ k = (625,6738,1,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0625.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P625L6487S10O0.box = b := Option.some.inj (sourceP625L6487S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0044.rowP625L6487S10O0 p w inside
  · subst k
    have same : P625L6487S13O0.box = b := Option.some.inj (sourceP625L6487S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0044.rowP625L6487S13O0 p w inside
  · subst k
    have same : P625L6499S6O0.box = b := Option.some.inj (sourceP625L6499S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0044.rowP625L6499S6O0 p w inside
  · subst k
    have same : P625L6500S2O0.box = b := Option.some.inj (sourceP625L6500S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0044.rowP625L6500S2O0 p w inside
  · subst k
    have same : P625L6505S3O0.box = b := Option.some.inj (sourceP625L6505S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0044.rowP625L6505S3O0 p w inside
  · subst k
    have same : P625L6547S3O0.box = b := Option.some.inj (sourceP625L6547S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0044.rowP625L6547S3O0 p w inside
  · subst k
    have same : P625L6563S4O0.box = b := Option.some.inj (sourceP625L6563S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0044.rowP625L6563S4O0 p w inside
  · subst k
    have same : P625L6564S5O0.box = b := Option.some.inj (sourceP625L6564S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0044.rowP625L6564S5O0 p w inside
  · subst k
    have same : P625L6564S13O0.box = b := Option.some.inj (sourceP625L6564S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0044.rowP625L6564S13O0 p w inside
  · subst k
    have same : P625L6595S3O0.box = b := Option.some.inj (sourceP625L6595S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0044.rowP625L6595S3O0 p w inside
  · subst k
    have same : P625L6679S2O0.box = b := Option.some.inj (sourceP625L6679S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0044.rowP625L6679S2O0 p w inside
  · subst k
    have same : P625L6680S2O0.box = b := Option.some.inj (sourceP625L6680S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0044.rowP625L6680S2O0 p w inside
  · subst k
    have same : P625L6728S1O0.box = b := Option.some.inj (sourceP625L6728S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0044.rowP625L6728S1O0 p w inside
  · subst k
    have same : P625L6735S1O0.box = b := Option.some.inj (sourceP625L6735S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0044.rowP625L6735S1O0 p w inside
  · subst k
    have same : P625L6735S2O0.box = b := Option.some.inj (sourceP625L6735S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0044.rowP625L6735S2O0 p w inside
  · subst k
    have same : P625L6738S1O0.box = b := Option.some.inj (sourceP625L6738S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0044.rowP625L6738S1O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0625Block0044
