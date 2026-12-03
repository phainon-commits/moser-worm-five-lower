import Cloud.Adaptive.Core
import Cloud.Route.Crop.IdentityPart1007
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.HistoricalPart1007
set_option maxRecDepth 131072
set_option maxHeartbeats 0
/-- Every entry in the literal destination shard retains its true part index. -/
theorem target_scope : Target1007.rows.all (fun e => decide (e.1.1 = 1007)) = true := by decide +kernel

theorem partOK : CloudAdaptive.partOK mixedView stationaryView 1007 := by
  intro k b hk found p w inside
  have atSource : SnapshotShard1007.source k = some b := by
    rw [← SnapshotShard1007.source_lookup k hk]
    exact found
  rcases IdentityPart1007.carries p w ⟨k,b,atSource,inside⟩ with high | ⟨j,z,hit,located⟩
  · exact .inl high
  · have mem := SparseInteger.lookup_mem Target1007.rows j z hit
    have hj : j.1 = 1007 := of_decide_eq_true ((List.all_eq_true.mp target_scope) (j,z) mem)
    exact .inr ⟨j,z,by simpa [SnapshotShard1007.target_lookup j hj] using hit,located⟩
end FifthStrict.CloudRoute.Crop.HistoricalPart1007
