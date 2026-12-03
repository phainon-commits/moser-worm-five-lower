import Cloud.Adaptive.Core
import Cloud.Route.Crop.IdentityPart0356
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.HistoricalPart0356
set_option maxRecDepth 131072
set_option maxHeartbeats 0
/-- Every entry in the literal destination shard retains its true part index. -/
theorem target_scope : Target0356.rows.all (fun e => decide (e.1.1 = 356)) = true := by decide +kernel

theorem partOK : CloudAdaptive.partOK mixedView stationaryView 356 := by
  intro k b hk found p w inside
  have atSource : SnapshotShard0356.source k = some b := by
    rw [← SnapshotShard0356.source_lookup k hk]
    exact found
  rcases IdentityPart0356.carries p w ⟨k,b,atSource,inside⟩ with high | ⟨j,z,hit,located⟩
  · exact .inl high
  · have mem := SparseInteger.lookup_mem Target0356.rows j z hit
    have hj : j.1 = 356 := of_decide_eq_true ((List.all_eq_true.mp target_scope) (j,z) mem)
    exact .inr ⟨j,z,by simpa [SnapshotShard0356.target_lookup j hj] using hit,located⟩
end FifthStrict.CloudRoute.Crop.HistoricalPart0356
