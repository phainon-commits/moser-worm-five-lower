import Cloud.Route.Crop.AppliedLinksPart0906Block0001
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0906Block0001
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((906,136,6,0),P906L136S6O0.box),((906,136,7,0),P906L136S7O0.box),((906,136,8,0),P906L136S8O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP906L136S6O0 : source (906,136,6,0) = some P906L136S6O0.box := rfl
theorem sourceP906L136S7O0 : source (906,136,7,0) = some P906L136S7O0.box := rfl
theorem sourceP906L136S8O0 : source (906,136,8,0) = some P906L136S8O0.box := rfl
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (906,136,6,0) ∨ k = (906,136,7,0) ∨ k = (906,136,8,0) := by
  have hk : k ∈ rows.map Prod.fst :=
    List.mem_map.mpr ⟨(k,b), FifthStrict.CloudRoute.SparseInteger.lookup_mem rows k b h, rfl⟩
  simpa only [rows, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] using hk

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0906.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1 | h2
  · subst k
    have same : P906L136S6O0.box = b := Option.some.inj (sourceP906L136S6O0.symm.trans found)
    subst b
    exact AppliedLinksPart0906Block0001.rowP906L136S6O0 p w inside
  · subst k
    have same : P906L136S7O0.box = b := Option.some.inj (sourceP906L136S7O0.symm.trans found)
    subst b
    exact AppliedLinksPart0906Block0001.rowP906L136S7O0 p w inside
  · subst k
    have same : P906L136S8O0.box = b := Option.some.inj (sourceP906L136S8O0.symm.trans found)
    subst b
    exact AppliedLinksPart0906Block0001.rowP906L136S8O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0906Block0001
