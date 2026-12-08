import Cloud.Route.Crop.AppliedLinksPart0625Block0048
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0625Block0048
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((625,7828,10,0),P625L7828S10O0.box),((625,7829,1,0),P625L7829S1O0.box),((625,7829,8,0),P625L7829S8O0.box),((625,7829,9,0),P625L7829S9O0.box),((625,7829,10,0),P625L7829S10O0.box),((625,7829,11,0),P625L7829S11O0.box),((625,7829,12,0),P625L7829S12O0.box),((625,7829,13,0),P625L7829S13O0.box),((625,7829,14,0),P625L7829S14O0.box),((625,7829,15,0),P625L7829S15O0.box),((625,7853,2,0),P625L7853S2O0.box),((625,7863,0,0),P625L7863S0O0.box),((625,7984,0,0),P625L7984S0O0.box),((625,7984,1,0),P625L7984S1O0.box),((625,7984,2,0),P625L7984S2O0.box),((625,7984,6,0),P625L7984S6O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP625L7828S10O0 : source (625,7828,10,0) = some P625L7828S10O0.box := by decide +kernel
theorem sourceP625L7829S1O0 : source (625,7829,1,0) = some P625L7829S1O0.box := by decide +kernel
theorem sourceP625L7829S8O0 : source (625,7829,8,0) = some P625L7829S8O0.box := by decide +kernel
theorem sourceP625L7829S9O0 : source (625,7829,9,0) = some P625L7829S9O0.box := by decide +kernel
theorem sourceP625L7829S10O0 : source (625,7829,10,0) = some P625L7829S10O0.box := by decide +kernel
theorem sourceP625L7829S11O0 : source (625,7829,11,0) = some P625L7829S11O0.box := by decide +kernel
theorem sourceP625L7829S12O0 : source (625,7829,12,0) = some P625L7829S12O0.box := by decide +kernel
theorem sourceP625L7829S13O0 : source (625,7829,13,0) = some P625L7829S13O0.box := by decide +kernel
theorem sourceP625L7829S14O0 : source (625,7829,14,0) = some P625L7829S14O0.box := by decide +kernel
theorem sourceP625L7829S15O0 : source (625,7829,15,0) = some P625L7829S15O0.box := by decide +kernel
theorem sourceP625L7853S2O0 : source (625,7853,2,0) = some P625L7853S2O0.box := by decide +kernel
theorem sourceP625L7863S0O0 : source (625,7863,0,0) = some P625L7863S0O0.box := by decide +kernel
theorem sourceP625L7984S0O0 : source (625,7984,0,0) = some P625L7984S0O0.box := by decide +kernel
theorem sourceP625L7984S1O0 : source (625,7984,1,0) = some P625L7984S1O0.box := by decide +kernel
theorem sourceP625L7984S2O0 : source (625,7984,2,0) = some P625L7984S2O0.box := by decide +kernel
theorem sourceP625L7984S6O0 : source (625,7984,6,0) = some P625L7984S6O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (625,7828,10,0) ∨ k = (625,7829,1,0) ∨ k = (625,7829,8,0) ∨ k = (625,7829,9,0) ∨ k = (625,7829,10,0) ∨ k = (625,7829,11,0) ∨ k = (625,7829,12,0) ∨ k = (625,7829,13,0) ∨ k = (625,7829,14,0) ∨ k = (625,7829,15,0) ∨ k = (625,7853,2,0) ∨ k = (625,7863,0,0) ∨ k = (625,7984,0,0) ∨ k = (625,7984,1,0) ∨ k = (625,7984,2,0) ∨ k = (625,7984,6,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0625.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P625L7828S10O0.box = b := Option.some.inj (sourceP625L7828S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0048.rowP625L7828S10O0 p w inside
  · subst k
    have same : P625L7829S1O0.box = b := Option.some.inj (sourceP625L7829S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0048.rowP625L7829S1O0 p w inside
  · subst k
    have same : P625L7829S8O0.box = b := Option.some.inj (sourceP625L7829S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0048.rowP625L7829S8O0 p w inside
  · subst k
    have same : P625L7829S9O0.box = b := Option.some.inj (sourceP625L7829S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0048.rowP625L7829S9O0 p w inside
  · subst k
    have same : P625L7829S10O0.box = b := Option.some.inj (sourceP625L7829S10O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0048.rowP625L7829S10O0 p w inside
  · subst k
    have same : P625L7829S11O0.box = b := Option.some.inj (sourceP625L7829S11O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0048.rowP625L7829S11O0 p w inside
  · subst k
    have same : P625L7829S12O0.box = b := Option.some.inj (sourceP625L7829S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0048.rowP625L7829S12O0 p w inside
  · subst k
    have same : P625L7829S13O0.box = b := Option.some.inj (sourceP625L7829S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0048.rowP625L7829S13O0 p w inside
  · subst k
    have same : P625L7829S14O0.box = b := Option.some.inj (sourceP625L7829S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0048.rowP625L7829S14O0 p w inside
  · subst k
    have same : P625L7829S15O0.box = b := Option.some.inj (sourceP625L7829S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0048.rowP625L7829S15O0 p w inside
  · subst k
    have same : P625L7853S2O0.box = b := Option.some.inj (sourceP625L7853S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0048.rowP625L7853S2O0 p w inside
  · subst k
    have same : P625L7863S0O0.box = b := Option.some.inj (sourceP625L7863S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0048.rowP625L7863S0O0 p w inside
  · subst k
    have same : P625L7984S0O0.box = b := Option.some.inj (sourceP625L7984S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0048.rowP625L7984S0O0 p w inside
  · subst k
    have same : P625L7984S1O0.box = b := Option.some.inj (sourceP625L7984S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0048.rowP625L7984S1O0 p w inside
  · subst k
    have same : P625L7984S2O0.box = b := Option.some.inj (sourceP625L7984S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0048.rowP625L7984S2O0 p w inside
  · subst k
    have same : P625L7984S6O0.box = b := Option.some.inj (sourceP625L7984S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0048.rowP625L7984S6O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0625Block0048
