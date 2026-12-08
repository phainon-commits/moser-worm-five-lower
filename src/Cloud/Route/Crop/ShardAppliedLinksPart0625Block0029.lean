import Cloud.Route.Crop.AppliedLinksPart0625Block0029
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0625Block0029
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((625,4997,2,0),P625L4997S2O0.box),((625,5000,4,0),P625L5000S4O0.box),((625,5000,5,0),P625L5000S5O0.box),((625,5008,1,0),P625L5008S1O0.box),((625,5008,13,0),P625L5008S13O0.box),((625,5009,5,0),P625L5009S5O0.box),((625,5009,9,0),P625L5009S9O0.box),((625,5009,16,0),P625L5009S16O0.box),((625,5028,0,0),P625L5028S0O0.box),((625,5029,0,0),P625L5029S0O0.box),((625,5029,3,0),P625L5029S3O0.box),((625,5029,4,0),P625L5029S4O0.box),((625,5029,5,0),P625L5029S5O0.box),((625,5029,6,0),P625L5029S6O0.box),((625,5029,14,0),P625L5029S14O0.box),((625,5065,0,0),P625L5065S0O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP625L4997S2O0 : source (625,4997,2,0) = some P625L4997S2O0.box := by decide +kernel
theorem sourceP625L5000S4O0 : source (625,5000,4,0) = some P625L5000S4O0.box := by decide +kernel
theorem sourceP625L5000S5O0 : source (625,5000,5,0) = some P625L5000S5O0.box := by decide +kernel
theorem sourceP625L5008S1O0 : source (625,5008,1,0) = some P625L5008S1O0.box := by decide +kernel
theorem sourceP625L5008S13O0 : source (625,5008,13,0) = some P625L5008S13O0.box := by decide +kernel
theorem sourceP625L5009S5O0 : source (625,5009,5,0) = some P625L5009S5O0.box := by decide +kernel
theorem sourceP625L5009S9O0 : source (625,5009,9,0) = some P625L5009S9O0.box := by decide +kernel
theorem sourceP625L5009S16O0 : source (625,5009,16,0) = some P625L5009S16O0.box := by decide +kernel
theorem sourceP625L5028S0O0 : source (625,5028,0,0) = some P625L5028S0O0.box := by decide +kernel
theorem sourceP625L5029S0O0 : source (625,5029,0,0) = some P625L5029S0O0.box := by decide +kernel
theorem sourceP625L5029S3O0 : source (625,5029,3,0) = some P625L5029S3O0.box := by decide +kernel
theorem sourceP625L5029S4O0 : source (625,5029,4,0) = some P625L5029S4O0.box := by decide +kernel
theorem sourceP625L5029S5O0 : source (625,5029,5,0) = some P625L5029S5O0.box := by decide +kernel
theorem sourceP625L5029S6O0 : source (625,5029,6,0) = some P625L5029S6O0.box := by decide +kernel
theorem sourceP625L5029S14O0 : source (625,5029,14,0) = some P625L5029S14O0.box := by decide +kernel
theorem sourceP625L5065S0O0 : source (625,5065,0,0) = some P625L5065S0O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (625,4997,2,0) ∨ k = (625,5000,4,0) ∨ k = (625,5000,5,0) ∨ k = (625,5008,1,0) ∨ k = (625,5008,13,0) ∨ k = (625,5009,5,0) ∨ k = (625,5009,9,0) ∨ k = (625,5009,16,0) ∨ k = (625,5028,0,0) ∨ k = (625,5029,0,0) ∨ k = (625,5029,3,0) ∨ k = (625,5029,4,0) ∨ k = (625,5029,5,0) ∨ k = (625,5029,6,0) ∨ k = (625,5029,14,0) ∨ k = (625,5065,0,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0625.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P625L4997S2O0.box = b := Option.some.inj (sourceP625L4997S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0029.rowP625L4997S2O0 p w inside
  · subst k
    have same : P625L5000S4O0.box = b := Option.some.inj (sourceP625L5000S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0029.rowP625L5000S4O0 p w inside
  · subst k
    have same : P625L5000S5O0.box = b := Option.some.inj (sourceP625L5000S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0029.rowP625L5000S5O0 p w inside
  · subst k
    have same : P625L5008S1O0.box = b := Option.some.inj (sourceP625L5008S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0029.rowP625L5008S1O0 p w inside
  · subst k
    have same : P625L5008S13O0.box = b := Option.some.inj (sourceP625L5008S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0029.rowP625L5008S13O0 p w inside
  · subst k
    have same : P625L5009S5O0.box = b := Option.some.inj (sourceP625L5009S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0029.rowP625L5009S5O0 p w inside
  · subst k
    have same : P625L5009S9O0.box = b := Option.some.inj (sourceP625L5009S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0029.rowP625L5009S9O0 p w inside
  · subst k
    have same : P625L5009S16O0.box = b := Option.some.inj (sourceP625L5009S16O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0029.rowP625L5009S16O0 p w inside
  · subst k
    have same : P625L5028S0O0.box = b := Option.some.inj (sourceP625L5028S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0029.rowP625L5028S0O0 p w inside
  · subst k
    have same : P625L5029S0O0.box = b := Option.some.inj (sourceP625L5029S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0029.rowP625L5029S0O0 p w inside
  · subst k
    have same : P625L5029S3O0.box = b := Option.some.inj (sourceP625L5029S3O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0029.rowP625L5029S3O0 p w inside
  · subst k
    have same : P625L5029S4O0.box = b := Option.some.inj (sourceP625L5029S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0029.rowP625L5029S4O0 p w inside
  · subst k
    have same : P625L5029S5O0.box = b := Option.some.inj (sourceP625L5029S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0029.rowP625L5029S5O0 p w inside
  · subst k
    have same : P625L5029S6O0.box = b := Option.some.inj (sourceP625L5029S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0029.rowP625L5029S6O0 p w inside
  · subst k
    have same : P625L5029S14O0.box = b := Option.some.inj (sourceP625L5029S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0029.rowP625L5029S14O0 p w inside
  · subst k
    have same : P625L5065S0O0.box = b := Option.some.inj (sourceP625L5065S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0029.rowP625L5065S0O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0625Block0029
