import Cloud.Route.Crop.AppliedLinksPart0465Block0000
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0465Block0000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def rows : List CropIntegerSnapshot.Entry := [((465,70,0,0),P465L70S0O0.box),((465,70,2,0),P465L70S2O0.box)]
def source : Ledger := CropIntegerSnapshot.ledger rows
theorem sourceP465L70S0O0 : source (465,70,0,0) = some P465L70S0O0.box := rfl
theorem sourceP465L70S2O0 : source (465,70,2,0) = some P465L70S2O0.box := rfl
theorem source_cases (k : Endpoint.Key) (b : Box) (h : source k = some b) : k = (465,70,0,0) ∨ k = (465,70,2,0) := by
  have hk : k ∈ rows.map Prod.fst :=
    List.mem_map.mpr ⟨(k,b), FifthStrict.CloudRoute.SparseInteger.lookup_mem rows k b h, rfl⟩
  simpa only [rows, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] using hk

theorem carries (p : Placement) (w : ℂ ≃ᵢ ℂ) (hit : member (nativeCoord p) source) :
    U4 < normArea5 p w ∨ member (nativeCoord p) Target0465.ledger := by
  obtain ⟨k,b,found,inside⟩ := hit
  rcases source_cases k b found with h0 | h1
  · subst k
    have same : P465L70S0O0.box = b := Option.some.inj (sourceP465L70S0O0.symm.trans found)
    subst b
    exact AppliedLinksPart0465Block0000.rowP465L70S0O0 p w inside
  · subst k
    have same : P465L70S2O0.box = b := Option.some.inj (sourceP465L70S2O0.symm.trans found)
    subst b
    exact AppliedLinksPart0465Block0000.rowP465L70S2O0 p w inside
end FifthStrict.CloudRoute.Crop.ShardAppliedLinksPart0465Block0000
