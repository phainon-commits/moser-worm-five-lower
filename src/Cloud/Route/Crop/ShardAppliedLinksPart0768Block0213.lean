import Cloud.Route.Crop.AppliedLinksPart0768Block0213
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0213
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((768,30113,14,0),P768L30113S14O0.box),((768,30117,0,0),P768L30117S0O0.box),((768,30117,4,0),P768L30117S4O0.box),((768,30125,15,0),P768L30125S15O0.box),((768,30131,0,0),P768L30131S0O0.box),((768,30131,1,0),P768L30131S1O0.box),((768,30131,16,0),P768L30131S16O0.box),((768,30131,17,0),P768L30131S17O0.box),((768,30140,0,0),P768L30140S0O0.box),((768,30141,1,0),P768L30141S1O0.box),((768,30159,16,0),P768L30159S16O0.box),((768,30161,8,0),P768L30161S8O0.box),((768,30161,9,0),P768L30161S9O0.box),((768,30166,0,0),P768L30166S0O0.box),((768,30168,0,0),P768L30168S0O0.box),((768,30171,2,0),P768L30171S2O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP768L30113S14O0 : source (768,30113,14,0) = some P768L30113S14O0.box := rfl
theorem sourceP768L30117S0O0 : source (768,30117,0,0) = some P768L30117S0O0.box := rfl
theorem sourceP768L30117S4O0 : source (768,30117,4,0) = some P768L30117S4O0.box := rfl
theorem sourceP768L30125S15O0 : source (768,30125,15,0) = some P768L30125S15O0.box := rfl
theorem sourceP768L30131S0O0 : source (768,30131,0,0) = some P768L30131S0O0.box := rfl
theorem sourceP768L30131S1O0 : source (768,30131,1,0) = some P768L30131S1O0.box := rfl
theorem sourceP768L30131S16O0 : source (768,30131,16,0) = some P768L30131S16O0.box := rfl
theorem sourceP768L30131S17O0 : source (768,30131,17,0) = some P768L30131S17O0.box := rfl
theorem sourceP768L30140S0O0 : source (768,30140,0,0) = some P768L30140S0O0.box := rfl
theorem sourceP768L30141S1O0 : source (768,30141,1,0) = some P768L30141S1O0.box := rfl
theorem sourceP768L30159S16O0 : source (768,30159,16,0) = some P768L30159S16O0.box := rfl
theorem sourceP768L30161S8O0 : source (768,30161,8,0) = some P768L30161S8O0.box := rfl
theorem sourceP768L30161S9O0 : source (768,30161,9,0) = some P768L30161S9O0.box := rfl
theorem sourceP768L30166S0O0 : source (768,30166,0,0) = some P768L30166S0O0.box := rfl
theorem sourceP768L30168S0O0 : source (768,30168,0,0) = some P768L30168S0O0.box := rfl
theorem sourceP768L30171S2O0 : source (768,30171,2,0) = some P768L30171S2O0.box := rfl
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (768,30113,14,0) ∨ k = (768,30117,0,0) ∨ k = (768,30117,4,0) ∨ k = (768,30125,15,0) ∨ k = (768,30131,0,0) ∨ k = (768,30131,1,0) ∨ k = (768,30131,16,0) ∨ k = (768,30131,17,0) ∨ k = (768,30140,0,0) ∨ k = (768,30141,1,0) ∨ k = (768,30159,16,0) ∨ k = (768,30161,8,0) ∨ k = (768,30161,9,0) ∨ k = (768,30166,0,0) ∨ k = (768,30168,0,0) ∨ k = (768,30171,2,0) := by
  have hk : k ∈ rows.map Prod.fst :=
    List.mem_map.mpr ⟨(k,b), FifthStrict.CloudRoute.SparseInteger.lookup_mem rows k b h, rfl⟩
  simpa only [rows, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] using hk

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0768.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · subst k
    have same : P768L30113S14O0.box = b := Option.some.inj (sourceP768L30113S14O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0213.rowP768L30113S14O0 p w inside
  · subst k
    have same : P768L30117S0O0.box = b := Option.some.inj (sourceP768L30117S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0213.rowP768L30117S0O0 p w inside
  · subst k
    have same : P768L30117S4O0.box = b := Option.some.inj (sourceP768L30117S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0213.rowP768L30117S4O0 p w inside
  · subst k
    have same : P768L30125S15O0.box = b := Option.some.inj (sourceP768L30125S15O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0213.rowP768L30125S15O0 p w inside
  · subst k
    have same : P768L30131S0O0.box = b := Option.some.inj (sourceP768L30131S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0213.rowP768L30131S0O0 p w inside
  · subst k
    have same : P768L30131S1O0.box = b := Option.some.inj (sourceP768L30131S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0213.rowP768L30131S1O0 p w inside
  · subst k
    have same : P768L30131S16O0.box = b := Option.some.inj (sourceP768L30131S16O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0213.rowP768L30131S16O0 p w inside
  · subst k
    have same : P768L30131S17O0.box = b := Option.some.inj (sourceP768L30131S17O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0213.rowP768L30131S17O0 p w inside
  · subst k
    have same : P768L30140S0O0.box = b := Option.some.inj (sourceP768L30140S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0213.rowP768L30140S0O0 p w inside
  · subst k
    have same : P768L30141S1O0.box = b := Option.some.inj (sourceP768L30141S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0213.rowP768L30141S1O0 p w inside
  · subst k
    have same : P768L30159S16O0.box = b := Option.some.inj (sourceP768L30159S16O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0213.rowP768L30159S16O0 p w inside
  · subst k
    have same : P768L30161S8O0.box = b := Option.some.inj (sourceP768L30161S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0213.rowP768L30161S8O0 p w inside
  · subst k
    have same : P768L30161S9O0.box = b := Option.some.inj (sourceP768L30161S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0213.rowP768L30161S9O0 p w inside
  · subst k
    have same : P768L30166S0O0.box = b := Option.some.inj (sourceP768L30166S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0213.rowP768L30166S0O0 p w inside
  · subst k
    have same : P768L30168S0O0.box = b := Option.some.inj (sourceP768L30168S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0213.rowP768L30168S0O0 p w inside
  · subst k
    have same : P768L30171S2O0.box = b := Option.some.inj (sourceP768L30171S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0768Block0213.rowP768L30171S2O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0768Block0213
