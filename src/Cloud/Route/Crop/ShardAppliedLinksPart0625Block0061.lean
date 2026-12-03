import Cloud.Route.Crop.AppliedLinksPart0625Block0061
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0625Block0061
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((625,9649,11,0),P625L9649S11O0.box),((625,9649,12,0),P625L9649S12O0.box),((625,9649,13,0),P625L9649S13O0.box),((625,9649,14,0),P625L9649S14O0.box),((625,9649,15,0),P625L9649S15O0.box),((625,9649,16,0),P625L9649S16O0.box),((625,9649,17,0),P625L9649S17O0.box),((625,9651,0,0),P625L9651S0O0.box),((625,9651,11,0),P625L9651S11O0.box),((625,9651,12,0),P625L9651S12O0.box),((625,9651,15,0),P625L9651S15O0.box),((625,9699,0,0),P625L9699S0O0.box),((625,9699,1,0),P625L9699S1O0.box),((625,9699,2,0),P625L9699S2O0.box),((625,9699,7,0),P625L9699S7O0.box),((625,9699,8,0),P625L9699S8O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP625L9649S11O0 : source (625,9649,11,0) = some P625L9649S11O0.box := by decide +kernel
theorem sourceP625L9649S12O0 : source (625,9649,12,0) = some P625L9649S12O0.box := by decide +kernel
theorem sourceP625L9649S13O0 : source (625,9649,13,0) = some P625L9649S13O0.box := by decide +kernel
theorem sourceP625L9649S14O0 : source (625,9649,14,0) = some P625L9649S14O0.box := by decide +kernel
theorem sourceP625L9649S15O0 : source (625,9649,15,0) = some P625L9649S15O0.box := by decide +kernel
theorem sourceP625L9649S16O0 : source (625,9649,16,0) = some P625L9649S16O0.box := by decide +kernel
theorem sourceP625L9649S17O0 : source (625,9649,17,0) = some P625L9649S17O0.box := by decide +kernel
theorem sourceP625L9651S0O0 : source (625,9651,0,0) = some P625L9651S0O0.box := by decide +kernel
theorem sourceP625L9651S11O0 : source (625,9651,11,0) = some P625L9651S11O0.box := by decide +kernel
theorem sourceP625L9651S12O0 : source (625,9651,12,0) = some P625L9651S12O0.box := by decide +kernel
theorem sourceP625L9651S15O0 : source (625,9651,15,0) = some P625L9651S15O0.box := by decide +kernel
theorem sourceP625L9699S0O0 : source (625,9699,0,0) = some P625L9699S0O0.box := by decide +kernel
theorem sourceP625L9699S1O0 : source (625,9699,1,0) = some P625L9699S1O0.box := by decide +kernel
theorem sourceP625L9699S2O0 : source (625,9699,2,0) = some P625L9699S2O0.box := by decide +kernel
theorem sourceP625L9699S7O0 : source (625,9699,7,0) = some P625L9699S7O0.box := by decide +kernel
theorem sourceP625L9699S8O0 : source (625,9699,8,0) = some P625L9699S8O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (625,9649,11,0) ∨ k = (625,9649,12,0) ∨ k = (625,9649,13,0) ∨ k = (625,9649,14,0) ∨ k = (625,9649,15,0) ∨ k = (625,9649,16,0) ∨ k = (625,9649,17,0) ∨ k = (625,9651,0,0) ∨ k = (625,9651,11,0) ∨ k = (625,9651,12,0) ∨ k = (625,9651,15,0) ∨ k = (625,9699,0,0) ∨ k = (625,9699,1,0) ∨ k = (625,9699,2,0) ∨ k = (625,9699,7,0) ∨ k = (625,9699,8,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0625.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P625L9649S11O0.box = b := Option.some.inj (sourceP625L9649S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0061.rowP625L9649S11O0 p w inside
  · subst k
    have same : P625L9649S12O0.box = b := Option.some.inj (sourceP625L9649S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0061.rowP625L9649S12O0 p w inside
  · subst k
    have same : P625L9649S13O0.box = b := Option.some.inj (sourceP625L9649S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0061.rowP625L9649S13O0 p w inside
  · subst k
    have same : P625L9649S14O0.box = b := Option.some.inj (sourceP625L9649S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0061.rowP625L9649S14O0 p w inside
  · subst k
    have same : P625L9649S15O0.box = b := Option.some.inj (sourceP625L9649S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0061.rowP625L9649S15O0 p w inside
  · subst k
    have same : P625L9649S16O0.box = b := Option.some.inj (sourceP625L9649S16O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0061.rowP625L9649S16O0 p w inside
  · subst k
    have same : P625L9649S17O0.box = b := Option.some.inj (sourceP625L9649S17O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0061.rowP625L9649S17O0 p w inside
  · subst k
    have same : P625L9651S0O0.box = b := Option.some.inj (sourceP625L9651S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0061.rowP625L9651S0O0 p w inside
  · subst k
    have same : P625L9651S11O0.box = b := Option.some.inj (sourceP625L9651S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0061.rowP625L9651S11O0 p w inside
  · subst k
    have same : P625L9651S12O0.box = b := Option.some.inj (sourceP625L9651S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0061.rowP625L9651S12O0 p w inside
  · subst k
    have same : P625L9651S15O0.box = b := Option.some.inj (sourceP625L9651S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0061.rowP625L9651S15O0 p w inside
  · subst k
    have same : P625L9699S0O0.box = b := Option.some.inj (sourceP625L9699S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0061.rowP625L9699S0O0 p w inside
  · subst k
    have same : P625L9699S1O0.box = b := Option.some.inj (sourceP625L9699S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0061.rowP625L9699S1O0 p w inside
  · subst k
    have same : P625L9699S2O0.box = b := Option.some.inj (sourceP625L9699S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0061.rowP625L9699S2O0 p w inside
  · subst k
    have same : P625L9699S7O0.box = b := Option.some.inj (sourceP625L9699S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0061.rowP625L9699S7O0 p w inside
  · subst k
    have same : P625L9699S8O0.box = b := Option.some.inj (sourceP625L9699S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0061.rowP625L9699S8O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0625Block0061
