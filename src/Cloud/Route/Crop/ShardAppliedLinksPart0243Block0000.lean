import Cloud.Route.Crop.AppliedLinksPart0243Block0000
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0243Block0000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((243,103,0,0),P243L103S0O0.box),((243,103,1,0),P243L103S1O0.box),((243,103,2,0),P243L103S2O0.box),((243,192,0,0),P243L192S0O0.box),((243,192,1,0),P243L192S1O0.box),((243,192,2,0),P243L192S2O0.box),((243,192,5,0),P243L192S5O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP243L103S0O0 : source (243,103,0,0) = some P243L103S0O0.box := rfl
theorem sourceP243L103S1O0 : source (243,103,1,0) = some P243L103S1O0.box := rfl
theorem sourceP243L103S2O0 : source (243,103,2,0) = some P243L103S2O0.box := rfl
theorem sourceP243L192S0O0 : source (243,192,0,0) = some P243L192S0O0.box := rfl
theorem sourceP243L192S1O0 : source (243,192,1,0) = some P243L192S1O0.box := rfl
theorem sourceP243L192S2O0 : source (243,192,2,0) = some P243L192S2O0.box := rfl
theorem sourceP243L192S5O0 : source (243,192,5,0) = some P243L192S5O0.box := rfl
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (243,103,0,0) ∨ k = (243,103,1,0) ∨ k = (243,103,2,0) ∨ k = (243,192,0,0) ∨ k = (243,192,1,0) ∨ k = (243,192,2,0) ∨ k = (243,192,5,0) := by
  have hk : k ∈ rows.map Prod.fst :=
    List.mem_map.mpr ⟨(k,b), FifthStrict.CloudRoute.SparseInteger.lookup_mem rows k b h, rfl⟩
  simpa only [rows, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] using hk

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0243.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3 | h4 | h5 | h6
  · subst k
    have same : P243L103S0O0.box = b := Option.some.inj (sourceP243L103S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0243Block0000.rowP243L103S0O0 p w inside
  · subst k
    have same : P243L103S1O0.box = b := Option.some.inj (sourceP243L103S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0243Block0000.rowP243L103S1O0 p w inside
  · subst k
    have same : P243L103S2O0.box = b := Option.some.inj (sourceP243L103S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0243Block0000.rowP243L103S2O0 p w inside
  · subst k
    have same : P243L192S0O0.box = b := Option.some.inj (sourceP243L192S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0243Block0000.rowP243L192S0O0 p w inside
  · subst k
    have same : P243L192S1O0.box = b := Option.some.inj (sourceP243L192S1O0.symm.trans found)
    subst b
    exact AppliedLinksPart0243Block0000.rowP243L192S1O0 p w inside
  · subst k
    have same : P243L192S2O0.box = b := Option.some.inj (sourceP243L192S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0243Block0000.rowP243L192S2O0 p w inside
  · subst k
    have same : P243L192S5O0.box = b := Option.some.inj (sourceP243L192S5O0.symm.trans found)
    subst b
    exact AppliedLinksPart0243Block0000.rowP243L192S5O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0243Block0000
