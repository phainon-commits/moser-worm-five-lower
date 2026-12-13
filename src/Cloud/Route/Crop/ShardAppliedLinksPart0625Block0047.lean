import Cloud.Route.Crop.AppliedLinksPart0625Block0047
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0625Block0047
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((625,7612,12,0),P625L7612S12O0.box),((625,7612,13,0),P625L7612S13O0.box),((625,7612,14,0),P625L7612S14O0.box),((625,7612,15,0),P625L7612S15O0.box),((625,7612,18,0),P625L7612S18O0.box),((625,7643,2,0),P625L7643S2O0.box),((625,7744,0,0),P625L7744S0O0.box),((625,7744,2,0),P625L7744S2O0.box),((625,7750,0,0),P625L7750S0O0.box),((625,7750,1,0),P625L7750S1O0.box),((625,7768,2,0),P625L7768S2O0.box),((625,7768,4,0),P625L7768S4O0.box),((625,7824,1,0),P625L7824S1O0.box),((625,7828,7,0),P625L7828S7O0.box),((625,7828,8,0),P625L7828S8O0.box),((625,7828,9,0),P625L7828S9O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP625L7612S12O0 : source (625,7612,12,0) = some P625L7612S12O0.box := rfl
theorem sourceP625L7612S13O0 : source (625,7612,13,0) = some P625L7612S13O0.box := rfl
theorem sourceP625L7612S14O0 : source (625,7612,14,0) = some P625L7612S14O0.box := rfl
theorem sourceP625L7612S15O0 : source (625,7612,15,0) = some P625L7612S15O0.box := rfl
theorem sourceP625L7612S18O0 : source (625,7612,18,0) = some P625L7612S18O0.box := rfl
theorem sourceP625L7643S2O0 : source (625,7643,2,0) = some P625L7643S2O0.box := rfl
theorem sourceP625L7744S0O0 : source (625,7744,0,0) = some P625L7744S0O0.box := rfl
theorem sourceP625L7744S2O0 : source (625,7744,2,0) = some P625L7744S2O0.box := rfl
theorem sourceP625L7750S0O0 : source (625,7750,0,0) = some P625L7750S0O0.box := rfl
theorem sourceP625L7750S1O0 : source (625,7750,1,0) = some P625L7750S1O0.box := rfl
theorem sourceP625L7768S2O0 : source (625,7768,2,0) = some P625L7768S2O0.box := rfl
theorem sourceP625L7768S4O0 : source (625,7768,4,0) = some P625L7768S4O0.box := rfl
theorem sourceP625L7824S1O0 : source (625,7824,1,0) = some P625L7824S1O0.box := rfl
theorem sourceP625L7828S7O0 : source (625,7828,7,0) = some P625L7828S7O0.box := rfl
theorem sourceP625L7828S8O0 : source (625,7828,8,0) = some P625L7828S8O0.box := rfl
theorem sourceP625L7828S9O0 : source (625,7828,9,0) = some P625L7828S9O0.box := rfl
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (625,7612,12,0) ∨ k = (625,7612,13,0) ∨ k = (625,7612,14,0) ∨ k = (625,7612,15,0) ∨ k = (625,7612,18,0) ∨ k = (625,7643,2,0) ∨ k = (625,7744,0,0) ∨ k = (625,7744,2,0) ∨ k = (625,7750,0,0) ∨ k = (625,7750,1,0) ∨ k = (625,7768,2,0) ∨ k = (625,7768,4,0) ∨ k = (625,7824,1,0) ∨ k = (625,7828,7,0) ∨ k = (625,7828,8,0) ∨ k = (625,7828,9,0) := by
  have hk : k ∈ rows.map Prod.fst :=
    List.mem_map.mpr ⟨(k,b), FifthStrict.CloudRoute.SparseInteger.lookup_mem rows k b h, rfl⟩
  simpa only [rows, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] using hk

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0625.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P625L7612S12O0.box = b := Option.some.inj (sourceP625L7612S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0047.rowP625L7612S12O0 p w inside
  · subst k
    have same : P625L7612S13O0.box = b := Option.some.inj (sourceP625L7612S13O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0047.rowP625L7612S13O0 p w inside
  · subst k
    have same : P625L7612S14O0.box = b := Option.some.inj (sourceP625L7612S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0047.rowP625L7612S14O0 p w inside
  · subst k
    have same : P625L7612S15O0.box = b := Option.some.inj (sourceP625L7612S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0047.rowP625L7612S15O0 p w inside
  · subst k
    have same : P625L7612S18O0.box = b := Option.some.inj (sourceP625L7612S18O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0047.rowP625L7612S18O0 p w inside
  · subst k
    have same : P625L7643S2O0.box = b := Option.some.inj (sourceP625L7643S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0047.rowP625L7643S2O0 p w inside
  · subst k
    have same : P625L7744S0O0.box = b := Option.some.inj (sourceP625L7744S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0047.rowP625L7744S0O0 p w inside
  · subst k
    have same : P625L7744S2O0.box = b := Option.some.inj (sourceP625L7744S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0047.rowP625L7744S2O0 p w inside
  · subst k
    have same : P625L7750S0O0.box = b := Option.some.inj (sourceP625L7750S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0047.rowP625L7750S0O0 p w inside
  · subst k
    have same : P625L7750S1O0.box = b := Option.some.inj (sourceP625L7750S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0047.rowP625L7750S1O0 p w inside
  · subst k
    have same : P625L7768S2O0.box = b := Option.some.inj (sourceP625L7768S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0047.rowP625L7768S2O0 p w inside
  · subst k
    have same : P625L7768S4O0.box = b := Option.some.inj (sourceP625L7768S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0047.rowP625L7768S4O0 p w inside
  · subst k
    have same : P625L7824S1O0.box = b := Option.some.inj (sourceP625L7824S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0047.rowP625L7824S1O0 p w inside
  · subst k
    have same : P625L7828S7O0.box = b := Option.some.inj (sourceP625L7828S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0047.rowP625L7828S7O0 p w inside
  · subst k
    have same : P625L7828S8O0.box = b := Option.some.inj (sourceP625L7828S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0047.rowP625L7828S8O0 p w inside
  · subst k
    have same : P625L7828S9O0.box = b := Option.some.inj (sourceP625L7828S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0625Block0047.rowP625L7828S9O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0625Block0047
