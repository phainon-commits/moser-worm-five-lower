import Cloud.Route.Crop.AppliedLinksPart0625Block0032
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0625Block0032
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((625,5149,3,0),P625L5149S3O0.box),((625,5149,4,0),P625L5149S4O0.box),((625,5149,5,0),P625L5149S5O0.box),((625,5149,6,0),P625L5149S6O0.box),((625,5149,7,0),P625L5149S7O0.box),((625,5149,8,0),P625L5149S8O0.box),((625,5149,9,0),P625L5149S9O0.box),((625,5149,10,0),P625L5149S10O0.box),((625,5149,11,0),P625L5149S11O0.box),((625,5149,12,0),P625L5149S12O0.box),((625,5149,13,0),P625L5149S13O0.box),((625,5149,14,0),P625L5149S14O0.box),((625,5149,15,0),P625L5149S15O0.box),((625,5149,16,0),P625L5149S16O0.box),((625,5149,17,0),P625L5149S17O0.box),((625,5149,18,0),P625L5149S18O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP625L5149S3O0 : source (625,5149,3,0) = some P625L5149S3O0.box := by decide +kernel
theorem sourceP625L5149S4O0 : source (625,5149,4,0) = some P625L5149S4O0.box := by decide +kernel
theorem sourceP625L5149S5O0 : source (625,5149,5,0) = some P625L5149S5O0.box := by decide +kernel
theorem sourceP625L5149S6O0 : source (625,5149,6,0) = some P625L5149S6O0.box := by decide +kernel
theorem sourceP625L5149S7O0 : source (625,5149,7,0) = some P625L5149S7O0.box := by decide +kernel
theorem sourceP625L5149S8O0 : source (625,5149,8,0) = some P625L5149S8O0.box := by decide +kernel
theorem sourceP625L5149S9O0 : source (625,5149,9,0) = some P625L5149S9O0.box := by decide +kernel
theorem sourceP625L5149S10O0 : source (625,5149,10,0) = some P625L5149S10O0.box := by decide +kernel
theorem sourceP625L5149S11O0 : source (625,5149,11,0) = some P625L5149S11O0.box := by decide +kernel
theorem sourceP625L5149S12O0 : source (625,5149,12,0) = some P625L5149S12O0.box := by decide +kernel
theorem sourceP625L5149S13O0 : source (625,5149,13,0) = some P625L5149S13O0.box := by decide +kernel
theorem sourceP625L5149S14O0 : source (625,5149,14,0) = some P625L5149S14O0.box := by decide +kernel
theorem sourceP625L5149S15O0 : source (625,5149,15,0) = some P625L5149S15O0.box := by decide +kernel
theorem sourceP625L5149S16O0 : source (625,5149,16,0) = some P625L5149S16O0.box := by decide +kernel
theorem sourceP625L5149S17O0 : source (625,5149,17,0) = some P625L5149S17O0.box := by decide +kernel
theorem sourceP625L5149S18O0 : source (625,5149,18,0) = some P625L5149S18O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (625,5149,3,0) ∨ k = (625,5149,4,0) ∨ k = (625,5149,5,0) ∨ k = (625,5149,6,0) ∨ k = (625,5149,7,0) ∨ k = (625,5149,8,0) ∨ k = (625,5149,9,0) ∨ k = (625,5149,10,0) ∨ k = (625,5149,11,0) ∨ k = (625,5149,12,0) ∨ k = (625,5149,13,0) ∨ k = (625,5149,14,0) ∨ k = (625,5149,15,0) ∨ k = (625,5149,16,0) ∨ k = (625,5149,17,0) ∨ k = (625,5149,18,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0625.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P625L5149S3O0.box = b := Option.some.inj (sourceP625L5149S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0032.rowP625L5149S3O0 p w inside
  · subst k
    have same : P625L5149S4O0.box = b := Option.some.inj (sourceP625L5149S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0032.rowP625L5149S4O0 p w inside
  · subst k
    have same : P625L5149S5O0.box = b := Option.some.inj (sourceP625L5149S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0032.rowP625L5149S5O0 p w inside
  · subst k
    have same : P625L5149S6O0.box = b := Option.some.inj (sourceP625L5149S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0032.rowP625L5149S6O0 p w inside
  · subst k
    have same : P625L5149S7O0.box = b := Option.some.inj (sourceP625L5149S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0032.rowP625L5149S7O0 p w inside
  · subst k
    have same : P625L5149S8O0.box = b := Option.some.inj (sourceP625L5149S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0032.rowP625L5149S8O0 p w inside
  · subst k
    have same : P625L5149S9O0.box = b := Option.some.inj (sourceP625L5149S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0032.rowP625L5149S9O0 p w inside
  · subst k
    have same : P625L5149S10O0.box = b := Option.some.inj (sourceP625L5149S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0032.rowP625L5149S10O0 p w inside
  · subst k
    have same : P625L5149S11O0.box = b := Option.some.inj (sourceP625L5149S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0032.rowP625L5149S11O0 p w inside
  · subst k
    have same : P625L5149S12O0.box = b := Option.some.inj (sourceP625L5149S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0032.rowP625L5149S12O0 p w inside
  · subst k
    have same : P625L5149S13O0.box = b := Option.some.inj (sourceP625L5149S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0032.rowP625L5149S13O0 p w inside
  · subst k
    have same : P625L5149S14O0.box = b := Option.some.inj (sourceP625L5149S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0032.rowP625L5149S14O0 p w inside
  · subst k
    have same : P625L5149S15O0.box = b := Option.some.inj (sourceP625L5149S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0032.rowP625L5149S15O0 p w inside
  · subst k
    have same : P625L5149S16O0.box = b := Option.some.inj (sourceP625L5149S16O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0032.rowP625L5149S16O0 p w inside
  · subst k
    have same : P625L5149S17O0.box = b := Option.some.inj (sourceP625L5149S17O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0032.rowP625L5149S17O0 p w inside
  · subst k
    have same : P625L5149S18O0.box = b := Option.some.inj (sourceP625L5149S18O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0032.rowP625L5149S18O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0625Block0032
