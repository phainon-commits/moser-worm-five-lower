import Cloud.Adaptive.Core
import Cloud.Route.Crop.IdentityPart0432
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.HistoricalPart0432
set_option maxRecDepth 131072
set_option maxHeartbeats 0
/-- Every entry in the literal destination shard retains its true part index. -/
theorem target_scope : Target0432.rows.all (fun e => decide (e.1.1 = 432)) = true := by decide +kernel

theorem partOK : CloudAdaptive.partOK mixedView stationaryView 432 := by
  intro k b hk found p w inside
  have atSource : SnapshotShard0432.source k = some b := by
    rw [← SnapshotShard0432.source_lookup k hk]
    exact found
  rcases IdentityPart0432.carries p w ⟨k,b,atSource,inside⟩ with high | ⟨j,z,hit,located⟩
  · exact .inl high
  · have mem := SparseInteger.lookup_mem Target0432.rows j z hit
    have hj : j.1 = 432 := of_decide_eq_true ((List.all_eq_true.mp target_scope) (j,z) mem)
    exact .inr ⟨j,z,by simpa [SnapshotShard0432.target_lookup j hj] using hit,located⟩
end FifthStrict.CloudRoute.Crop.HistoricalPart0432
