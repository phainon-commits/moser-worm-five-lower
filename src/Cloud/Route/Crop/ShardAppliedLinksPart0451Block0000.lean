import Cloud.Route.Crop.AppliedLinksPart0451Block0000
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0451Block0000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((451,28,0,0),P451L28S0O0.box),((451,103,0,0),P451L103S0O0.box),((451,103,2,0),P451L103S2O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP451L28S0O0 : source (451,28,0,0) = some P451L28S0O0.box := rfl
theorem sourceP451L103S0O0 : source (451,103,0,0) = some P451L103S0O0.box := rfl
theorem sourceP451L103S2O0 : source (451,103,2,0) = some P451L103S2O0.box := rfl
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (451,28,0,0) ∨ k = (451,103,0,0) ∨ k = (451,103,2,0) := by
  have hk : k ∈ rows.map Prod.fst :=
    List.mem_map.mpr ⟨(k,b), FifthStrict.CloudRoute.SparseInteger.lookup_mem rows k b h, rfl⟩
  simpa only [rows, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] using hk

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0451.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2
  · subst k
    have same : P451L28S0O0.box = b := Option.some.inj (sourceP451L28S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0451Block0000.rowP451L28S0O0 p w inside
  · subst k
    have same : P451L103S0O0.box = b := Option.some.inj (sourceP451L103S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0451Block0000.rowP451L103S0O0 p w inside
  · subst k
    have same : P451L103S2O0.box = b := Option.some.inj (sourceP451L103S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0451Block0000.rowP451L103S2O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0451Block0000
