import Cloud.Route.Crop.AppliedLinksPart0369Block0032
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0369Block0032
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((369,5464,7,0),P369L5464S7O0.box),((369,5464,8,0),P369L5464S8O0.box),((369,5464,9,0),P369L5464S9O0.box),((369,5464,12,0),P369L5464S12O0.box),((369,5469,0,0),P369L5469S0O0.box),((369,5469,1,0),P369L5469S1O0.box),((369,5610,0,0),P369L5610S0O0.box),((369,5699,6,0),P369L5699S6O0.box),((369,5699,7,0),P369L5699S7O0.box),((369,6102,0,0),P369L6102S0O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP369L5464S7O0 : source (369,5464,7,0) = some P369L5464S7O0.box := rfl
theorem sourceP369L5464S8O0 : source (369,5464,8,0) = some P369L5464S8O0.box := rfl
theorem sourceP369L5464S9O0 : source (369,5464,9,0) = some P369L5464S9O0.box := rfl
theorem sourceP369L5464S12O0 : source (369,5464,12,0) = some P369L5464S12O0.box := rfl
theorem sourceP369L5469S0O0 : source (369,5469,0,0) = some P369L5469S0O0.box := rfl
theorem sourceP369L5469S1O0 : source (369,5469,1,0) = some P369L5469S1O0.box := rfl
theorem sourceP369L5610S0O0 : source (369,5610,0,0) = some P369L5610S0O0.box := rfl
theorem sourceP369L5699S6O0 : source (369,5699,6,0) = some P369L5699S6O0.box := rfl
theorem sourceP369L5699S7O0 : source (369,5699,7,0) = some P369L5699S7O0.box := rfl
theorem sourceP369L6102S0O0 : source (369,6102,0,0) = some P369L6102S0O0.box := rfl
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (369,5464,7,0) ∨ k = (369,5464,8,0) ∨ k = (369,5464,9,0) ∨ k = (369,5464,12,0) ∨ k = (369,5469,0,0) ∨ k = (369,5469,1,0) ∨ k = (369,5610,0,0) ∨ k = (369,5699,6,0) ∨ k = (369,5699,7,0) ∨ k = (369,6102,0,0) := by
  have hk : k ∈ rows.map Prod.fst :=
    List.mem_map.mpr ⟨(k,b), FifthStrict.CloudRoute.SparseInteger.lookup_mem rows k b h, rfl⟩
  simpa only [rows, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] using hk

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0369.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9
  · subst k
    have same : P369L5464S7O0.box = b := Option.some.inj (sourceP369L5464S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0032.rowP369L5464S7O0 p w inside
  · subst k
    have same : P369L5464S8O0.box = b := Option.some.inj (sourceP369L5464S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0032.rowP369L5464S8O0 p w inside
  · subst k
    have same : P369L5464S9O0.box = b := Option.some.inj (sourceP369L5464S9O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0032.rowP369L5464S9O0 p w inside
  · subst k
    have same : P369L5464S12O0.box = b := Option.some.inj (sourceP369L5464S12O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0032.rowP369L5464S12O0 p w inside
  · subst k
    have same : P369L5469S0O0.box = b := Option.some.inj (sourceP369L5469S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0032.rowP369L5469S0O0 p w inside
  · subst k
    have same : P369L5469S1O0.box = b := Option.some.inj (sourceP369L5469S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0032.rowP369L5469S1O0 p w inside
  · subst k
    have same : P369L5610S0O0.box = b := Option.some.inj (sourceP369L5610S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0032.rowP369L5610S0O0 p w inside
  · subst k
    have same : P369L5699S6O0.box = b := Option.some.inj (sourceP369L5699S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0032.rowP369L5699S6O0 p w inside
  · subst k
    have same : P369L5699S7O0.box = b := Option.some.inj (sourceP369L5699S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0032.rowP369L5699S7O0 p w inside
  · subst k
    have same : P369L6102S0O0.box = b := Option.some.inj (sourceP369L6102S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0369Block0032.rowP369L6102S0O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0369Block0032
