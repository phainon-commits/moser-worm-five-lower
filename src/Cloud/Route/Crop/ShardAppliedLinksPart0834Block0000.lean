import Cloud.Route.Crop.AppliedLinksPart0834Block0000
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0834Block0000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((834,420,0,0),P834L420S0O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP834L420S0O0 : source (834,420,0,0) = some P834L420S0O0.box := rfl
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (834,420,0,0) := by
  have hk : k ∈ rows.map Prod.fst :=
    List.mem_map.mpr ⟨(k,b), FifthStrict.CloudRoute.SparseInteger.lookup_mem rows k b h, rfl⟩
  simpa only [rows, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] using hk

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0834.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  have h0 := source_cases k b found
  subst k
  have same : P834L420S0O0.box = b := Option.some.inj (sourceP834L420S0O0.symm.trans found)
  subst b
  exact AppliedLinksPart0834Block0000.rowP834L420S0O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0834Block0000
