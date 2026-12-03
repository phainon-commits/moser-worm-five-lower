import Cloud.Adaptive.Core
import Cloud.Route.Crop.IdentityPart0958
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.HistoricalPart0958
set_option maxRecDepth 131072
set_option maxHeartbeats 0
/-- Every entry in the literal destination shard retains its true part index. -/
theorem target_scope : Target0958.rows.all (fun e => decide (e.1.1 = 958)) = true := by decide +kernel

theorem partOK : CloudAdaptive.partOK mixedView stationaryView 958 := by
  intro k b hk found p w inside
  have atSource : SnapshotShard0958.source k = some b := by
    rw [← SnapshotShard0958.source_lookup k hk]
    exact found
  rcases IdentityPart0958.carries p w ⟨k,b,atSource,inside⟩ with high | ⟨j,z,hit,located⟩
  · exact .inl high
  · have mem := SparseInteger.lookup_mem Target0958.rows j z hit
    have hj : j.1 = 958 := of_decide_eq_true ((List.all_eq_true.mp target_scope) (j,z) mem)
    exact .inr ⟨j,z,by simpa [SnapshotShard0958.target_lookup j hj] using hit,located⟩
end FifthStrict.CloudRoute.Crop.HistoricalPart0958
