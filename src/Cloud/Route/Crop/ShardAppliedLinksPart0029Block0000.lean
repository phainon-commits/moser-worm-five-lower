import Cloud.Route.Crop.AppliedLinksPart0029Block0000
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0029Block0000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((29,132,0,0),P29L132S0O0.box),((29,132,1,0),P29L132S1O0.box),((29,132,2,0),P29L132S2O0.box),((29,132,4,0),P29L132S4O0.box),((29,162,0,0),P29L162S0O0.box),((29,162,1,0),P29L162S1O0.box),((29,334,1,0),P29L334S1O0.box),((29,334,6,0),P29L334S6O0.box),((29,334,7,0),P29L334S7O0.box),((29,334,8,0),P29L334S8O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP29L132S0O0 : source (29,132,0,0) = some P29L132S0O0.box := rfl
theorem sourceP29L132S1O0 : source (29,132,1,0) = some P29L132S1O0.box := rfl
theorem sourceP29L132S2O0 : source (29,132,2,0) = some P29L132S2O0.box := rfl
theorem sourceP29L132S4O0 : source (29,132,4,0) = some P29L132S4O0.box := rfl
theorem sourceP29L162S0O0 : source (29,162,0,0) = some P29L162S0O0.box := rfl
theorem sourceP29L162S1O0 : source (29,162,1,0) = some P29L162S1O0.box := rfl
theorem sourceP29L334S1O0 : source (29,334,1,0) = some P29L334S1O0.box := rfl
theorem sourceP29L334S6O0 : source (29,334,6,0) = some P29L334S6O0.box := rfl
theorem sourceP29L334S7O0 : source (29,334,7,0) = some P29L334S7O0.box := rfl
theorem sourceP29L334S8O0 : source (29,334,8,0) = some P29L334S8O0.box := rfl
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (29,132,0,0) ∨ k = (29,132,1,0) ∨ k = (29,132,2,0) ∨ k = (29,132,4,0) ∨ k = (29,162,0,0) ∨ k = (29,162,1,0) ∨ k = (29,334,1,0) ∨ k = (29,334,6,0) ∨ k = (29,334,7,0) ∨ k = (29,334,8,0) := by
  have hk : k ∈ rows.map Prod.fst :=
    List.mem_map.mpr ⟨(k,b), FifthStrict.CloudRoute.SparseInteger.lookup_mem rows k b h, rfl⟩
  simpa only [rows, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] using hk

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0029.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9
  · subst k
    have same : P29L132S0O0.box = b := Option.some.inj (sourceP29L132S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0029Block0000.rowP29L132S0O0 p w inside
  · subst k
    have same : P29L132S1O0.box = b := Option.some.inj (sourceP29L132S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0029Block0000.rowP29L132S1O0 p w inside
  · subst k
    have same : P29L132S2O0.box = b := Option.some.inj (sourceP29L132S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0029Block0000.rowP29L132S2O0 p w inside
  · subst k
    have same : P29L132S4O0.box = b := Option.some.inj (sourceP29L132S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0029Block0000.rowP29L132S4O0 p w inside
  · subst k
    have same : P29L162S0O0.box = b := Option.some.inj (sourceP29L162S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0029Block0000.rowP29L162S0O0 p w inside
  · subst k
    have same : P29L162S1O0.box = b := Option.some.inj (sourceP29L162S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0029Block0000.rowP29L162S1O0 p w inside
  · subst k
    have same : P29L334S1O0.box = b := Option.some.inj (sourceP29L334S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0029Block0000.rowP29L334S1O0 p w inside
  · subst k
    have same : P29L334S6O0.box = b := Option.some.inj (sourceP29L334S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0029Block0000.rowP29L334S6O0 p w inside
  · subst k
    have same : P29L334S7O0.box = b := Option.some.inj (sourceP29L334S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0029Block0000.rowP29L334S7O0 p w inside
  · subst k
    have same : P29L334S8O0.box = b := Option.some.inj (sourceP29L334S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0029Block0000.rowP29L334S8O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0029Block0000
