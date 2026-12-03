import Cloud.Adaptive.Core
import Cloud.Route.Crop.IdentityPart0969
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.HistoricalPart0969
set_option maxRecDepth 131072
set_option maxHeartbeats 0
/-- Every entry in the literal destination shard retains its true part index. -/
theorem target_scope : Target0969.rows.all (fun e => decide (e.1.1 = 969)) = true := by decide +kernel

theorem partOK : CloudAdaptive.partOK mixedView stationaryView 969 := by
  intro k b hk found p w inside
  have atSource : SnapshotShard0969.source k = some b := by
    rw [← SnapshotShard0969.source_lookup k hk]
    exact found
  rcases IdentityPart0969.carries p w ⟨k,b,atSource,inside⟩ with high | ⟨j,z,hit,located⟩
  · exact .inl high
  · have mem := SparseInteger.lookup_mem Target0969.rows j z hit
    have hj : j.1 = 969 := of_decide_eq_true ((List.all_eq_true.mp target_scope) (j,z) mem)
    exact .inr ⟨j,z,by simpa [SnapshotShard0969.target_lookup j hj] using hit,located⟩
end FifthStrict.CloudRoute.Crop.HistoricalPart0969
