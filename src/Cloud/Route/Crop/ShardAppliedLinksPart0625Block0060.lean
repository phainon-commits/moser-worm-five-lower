import Cloud.Route.Crop.AppliedLinksPart0625Block0060
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0625Block0060
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((625,9645,2,0),P625L9645S2O0.box),((625,9645,3,0),P625L9645S3O0.box),((625,9645,4,0),P625L9645S4O0.box),((625,9645,5,0),P625L9645S5O0.box),((625,9645,6,0),P625L9645S6O0.box),((625,9645,7,0),P625L9645S7O0.box),((625,9645,12,0),P625L9645S12O0.box),((625,9645,14,0),P625L9645S14O0.box),((625,9645,16,0),P625L9645S16O0.box),((625,9645,17,0),P625L9645S17O0.box),((625,9645,18,0),P625L9645S18O0.box),((625,9645,19,0),P625L9645S19O0.box),((625,9645,20,0),P625L9645S20O0.box),((625,9645,21,0),P625L9645S21O0.box),((625,9645,22,0),P625L9645S22O0.box),((625,9649,10,0),P625L9649S10O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP625L9645S2O0 : source (625,9645,2,0) = some P625L9645S2O0.box := by decide +kernel
theorem sourceP625L9645S3O0 : source (625,9645,3,0) = some P625L9645S3O0.box := by decide +kernel
theorem sourceP625L9645S4O0 : source (625,9645,4,0) = some P625L9645S4O0.box := by decide +kernel
theorem sourceP625L9645S5O0 : source (625,9645,5,0) = some P625L9645S5O0.box := by decide +kernel
theorem sourceP625L9645S6O0 : source (625,9645,6,0) = some P625L9645S6O0.box := by decide +kernel
theorem sourceP625L9645S7O0 : source (625,9645,7,0) = some P625L9645S7O0.box := by decide +kernel
theorem sourceP625L9645S12O0 : source (625,9645,12,0) = some P625L9645S12O0.box := by decide +kernel
theorem sourceP625L9645S14O0 : source (625,9645,14,0) = some P625L9645S14O0.box := by decide +kernel
theorem sourceP625L9645S16O0 : source (625,9645,16,0) = some P625L9645S16O0.box := by decide +kernel
theorem sourceP625L9645S17O0 : source (625,9645,17,0) = some P625L9645S17O0.box := by decide +kernel
theorem sourceP625L9645S18O0 : source (625,9645,18,0) = some P625L9645S18O0.box := by decide +kernel
theorem sourceP625L9645S19O0 : source (625,9645,19,0) = some P625L9645S19O0.box := by decide +kernel
theorem sourceP625L9645S20O0 : source (625,9645,20,0) = some P625L9645S20O0.box := by decide +kernel
theorem sourceP625L9645S21O0 : source (625,9645,21,0) = some P625L9645S21O0.box := by decide +kernel
theorem sourceP625L9645S22O0 : source (625,9645,22,0) = some P625L9645S22O0.box := by decide +kernel
theorem sourceP625L9649S10O0 : source (625,9649,10,0) = some P625L9649S10O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (625,9645,2,0) ∨ k = (625,9645,3,0) ∨ k = (625,9645,4,0) ∨ k = (625,9645,5,0) ∨ k = (625,9645,6,0) ∨ k = (625,9645,7,0) ∨ k = (625,9645,12,0) ∨ k = (625,9645,14,0) ∨ k = (625,9645,16,0) ∨ k = (625,9645,17,0) ∨ k = (625,9645,18,0) ∨ k = (625,9645,19,0) ∨ k = (625,9645,20,0) ∨ k = (625,9645,21,0) ∨ k = (625,9645,22,0) ∨ k = (625,9649,10,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0625.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P625L9645S2O0.box = b := Option.some.inj (sourceP625L9645S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0060.rowP625L9645S2O0 p w inside
  · subst k
    have same : P625L9645S3O0.box = b := Option.some.inj (sourceP625L9645S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0060.rowP625L9645S3O0 p w inside
  · subst k
    have same : P625L9645S4O0.box = b := Option.some.inj (sourceP625L9645S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0060.rowP625L9645S4O0 p w inside
  · subst k
    have same : P625L9645S5O0.box = b := Option.some.inj (sourceP625L9645S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0060.rowP625L9645S5O0 p w inside
  · subst k
    have same : P625L9645S6O0.box = b := Option.some.inj (sourceP625L9645S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0060.rowP625L9645S6O0 p w inside
  · subst k
    have same : P625L9645S7O0.box = b := Option.some.inj (sourceP625L9645S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0060.rowP625L9645S7O0 p w inside
  · subst k
    have same : P625L9645S12O0.box = b := Option.some.inj (sourceP625L9645S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0060.rowP625L9645S12O0 p w inside
  · subst k
    have same : P625L9645S14O0.box = b := Option.some.inj (sourceP625L9645S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0060.rowP625L9645S14O0 p w inside
  · subst k
    have same : P625L9645S16O0.box = b := Option.some.inj (sourceP625L9645S16O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0060.rowP625L9645S16O0 p w inside
  · subst k
    have same : P625L9645S17O0.box = b := Option.some.inj (sourceP625L9645S17O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0060.rowP625L9645S17O0 p w inside
  · subst k
    have same : P625L9645S18O0.box = b := Option.some.inj (sourceP625L9645S18O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0060.rowP625L9645S18O0 p w inside
  · subst k
    have same : P625L9645S19O0.box = b := Option.some.inj (sourceP625L9645S19O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0060.rowP625L9645S19O0 p w inside
  · subst k
    have same : P625L9645S20O0.box = b := Option.some.inj (sourceP625L9645S20O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0060.rowP625L9645S20O0 p w inside
  · subst k
    have same : P625L9645S21O0.box = b := Option.some.inj (sourceP625L9645S21O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0060.rowP625L9645S21O0 p w inside
  · subst k
    have same : P625L9645S22O0.box = b := Option.some.inj (sourceP625L9645S22O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0060.rowP625L9645S22O0 p w inside
  · subst k
    have same : P625L9649S10O0.box = b := Option.some.inj (sourceP625L9649S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0060.rowP625L9649S10O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0625Block0060
