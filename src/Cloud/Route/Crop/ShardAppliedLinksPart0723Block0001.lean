import Cloud.Route.Crop.AppliedLinksPart0723Block0001
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0723Block0001
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((723,712,6,0),P723L712S6O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP723L712S6O0 : source (723,712,6,0) = some P723L712S6O0.box := rfl
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (723,712,6,0) := by
  have hk : k ∈ rows.map Prod.fst :=
    List.mem_map.mpr ⟨(k,b), FifthStrict.CloudRoute.SparseInteger.lookup_mem rows k b h, rfl⟩
  simpa only [rows, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] using hk

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0723.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  have h0 := source_cases k b found
  subst k
  have same : P723L712S6O0.box = b := Option.some.inj (sourceP723L712S6O0.symm.trans found)
  subst b
  exact AppliedLinksPart0723Block0001.rowP723L712S6O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0723Block0001
