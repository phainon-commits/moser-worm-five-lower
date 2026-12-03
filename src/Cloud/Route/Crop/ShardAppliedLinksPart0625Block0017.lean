import Cloud.Route.Crop.AppliedLinksPart0625Block0017
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0625Block0017
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((625,2551,4,0),P625L2551S4O0.box),((625,2620,0,0),P625L2620S0O0.box),((625,2620,1,0),P625L2620S1O0.box),((625,2622,0,0),P625L2622S0O0.box),((625,2789,1,0),P625L2789S1O0.box),((625,2789,4,0),P625L2789S4O0.box),((625,2864,0,0),P625L2864S0O0.box),((625,2953,0,0),P625L2953S0O0.box),((625,2953,1,0),P625L2953S1O0.box),((625,2953,2,0),P625L2953S2O0.box),((625,2976,0,0),P625L2976S0O0.box),((625,3019,2,0),P625L3019S2O0.box),((625,3019,4,0),P625L3019S4O0.box),((625,3019,6,0),P625L3019S6O0.box),((625,3019,8,0),P625L3019S8O0.box),((625,3019,9,0),P625L3019S9O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP625L2551S4O0 : source (625,2551,4,0) = some P625L2551S4O0.box := by decide +kernel
theorem sourceP625L2620S0O0 : source (625,2620,0,0) = some P625L2620S0O0.box := by decide +kernel
theorem sourceP625L2620S1O0 : source (625,2620,1,0) = some P625L2620S1O0.box := by decide +kernel
theorem sourceP625L2622S0O0 : source (625,2622,0,0) = some P625L2622S0O0.box := by decide +kernel
theorem sourceP625L2789S1O0 : source (625,2789,1,0) = some P625L2789S1O0.box := by decide +kernel
theorem sourceP625L2789S4O0 : source (625,2789,4,0) = some P625L2789S4O0.box := by decide +kernel
theorem sourceP625L2864S0O0 : source (625,2864,0,0) = some P625L2864S0O0.box := by decide +kernel
theorem sourceP625L2953S0O0 : source (625,2953,0,0) = some P625L2953S0O0.box := by decide +kernel
theorem sourceP625L2953S1O0 : source (625,2953,1,0) = some P625L2953S1O0.box := by decide +kernel
theorem sourceP625L2953S2O0 : source (625,2953,2,0) = some P625L2953S2O0.box := by decide +kernel
theorem sourceP625L2976S0O0 : source (625,2976,0,0) = some P625L2976S0O0.box := by decide +kernel
theorem sourceP625L3019S2O0 : source (625,3019,2,0) = some P625L3019S2O0.box := by decide +kernel
theorem sourceP625L3019S4O0 : source (625,3019,4,0) = some P625L3019S4O0.box := by decide +kernel
theorem sourceP625L3019S6O0 : source (625,3019,6,0) = some P625L3019S6O0.box := by decide +kernel
theorem sourceP625L3019S8O0 : source (625,3019,8,0) = some P625L3019S8O0.box := by decide +kernel
theorem sourceP625L3019S9O0 : source (625,3019,9,0) = some P625L3019S9O0.box := by decide +kernel
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (625,2551,4,0) ∨ k = (625,2620,0,0) ∨ k = (625,2620,1,0) ∨ k = (625,2622,0,0) ∨ k = (625,2789,1,0) ∨ k = (625,2789,4,0) ∨ k = (625,2864,0,0) ∨ k = (625,2953,0,0) ∨ k = (625,2953,1,0) ∨ k = (625,2953,2,0) ∨ k = (625,2976,0,0) ∨ k = (625,3019,2,0) ∨ k = (625,3019,4,0) ∨ k = (625,3019,6,0) ∨ k = (625,3019,8,0) ∨ k = (625,3019,9,0) := by
  simp [source, CropIntegerSnapshot.ledger, rows, List.findSome?] at h
  aesop

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0625.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P625L2551S4O0.box = b := Option.some.inj (sourceP625L2551S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0017.rowP625L2551S4O0 p w inside
  · subst k
    have same : P625L2620S0O0.box = b := Option.some.inj (sourceP625L2620S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0017.rowP625L2620S0O0 p w inside
  · subst k
    have same : P625L2620S1O0.box = b := Option.some.inj (sourceP625L2620S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0017.rowP625L2620S1O0 p w inside
  · subst k
    have same : P625L2622S0O0.box = b := Option.some.inj (sourceP625L2622S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0017.rowP625L2622S0O0 p w inside
  · subst k
    have same : P625L2789S1O0.box = b := Option.some.inj (sourceP625L2789S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0017.rowP625L2789S1O0 p w inside
  · subst k
    have same : P625L2789S4O0.box = b := Option.some.inj (sourceP625L2789S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0017.rowP625L2789S4O0 p w inside
  · subst k
    have same : P625L2864S0O0.box = b := Option.some.inj (sourceP625L2864S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0017.rowP625L2864S0O0 p w inside
  · subst k
    have same : P625L2953S0O0.box = b := Option.some.inj (sourceP625L2953S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0017.rowP625L2953S0O0 p w inside
  · subst k
    have same : P625L2953S1O0.box = b := Option.some.inj (sourceP625L2953S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0017.rowP625L2953S1O0 p w inside
  · subst k
    have same : P625L2953S2O0.box = b := Option.some.inj (sourceP625L2953S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0017.rowP625L2953S2O0 p w inside
  · subst k
    have same : P625L2976S0O0.box = b := Option.some.inj (sourceP625L2976S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0017.rowP625L2976S0O0 p w inside
  · subst k
    have same : P625L3019S2O0.box = b := Option.some.inj (sourceP625L3019S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0017.rowP625L3019S2O0 p w inside
  · subst k
    have same : P625L3019S4O0.box = b := Option.some.inj (sourceP625L3019S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0017.rowP625L3019S4O0 p w inside
  · subst k
    have same : P625L3019S6O0.box = b := Option.some.inj (sourceP625L3019S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0017.rowP625L3019S6O0 p w inside
  · subst k
    have same : P625L3019S8O0.box = b := Option.some.inj (sourceP625L3019S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0017.rowP625L3019S8O0 p w inside
  · subst k
    have same : P625L3019S9O0.box = b := Option.some.inj (sourceP625L3019S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0017.rowP625L3019S9O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0625Block0017
