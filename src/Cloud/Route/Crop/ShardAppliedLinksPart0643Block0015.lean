import Cloud.Route.Crop.AppliedLinksPart0643Block0015
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0643Block0015
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((643,5006,2,0),P643L5006S2O0.box),((643,5037,0,0),P643L5037S0O0.box),((643,5049,2,0),P643L5049S2O0.box),((643,5106,4,0),P643L5106S4O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP643L5006S2O0 : source (643,5006,2,0) = some P643L5006S2O0.box := rfl
theorem sourceP643L5037S0O0 : source (643,5037,0,0) = some P643L5037S0O0.box := rfl
theorem sourceP643L5049S2O0 : source (643,5049,2,0) = some P643L5049S2O0.box := rfl
theorem sourceP643L5106S4O0 : source (643,5106,4,0) = some P643L5106S4O0.box := rfl
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (643,5006,2,0) ∨ k = (643,5037,0,0) ∨ k = (643,5049,2,0) ∨ k = (643,5106,4,0) := by
  have hk : k ∈ rows.map Prod.fst :=
    List.mem_map.mpr ⟨(k,b), FifthStrict.CloudRoute.SparseInteger.lookup_mem rows k b h, rfl⟩
  simpa only [rows, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] using hk

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0643.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2 | h3
  · subst k
    have same : P643L5006S2O0.box = b := Option.some.inj (sourceP643L5006S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0015.rowP643L5006S2O0 p w inside
  · subst k
    have same : P643L5037S0O0.box = b := Option.some.inj (sourceP643L5037S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0015.rowP643L5037S0O0 p w inside
  · subst k
    have same : P643L5049S2O0.box = b := Option.some.inj (sourceP643L5049S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0015.rowP643L5049S2O0 p w inside
  · subst k
    have same : P643L5106S4O0.box = b := Option.some.inj (sourceP643L5106S4O0.symm.trans found)
    subst b
    exact AppliedLinksPart0643Block0015.rowP643L5106S4O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0643Block0015
