import Cloud.Adaptive.Core
import Cloud.Route.Crop.IdentityPart0219
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.HistoricalPart0219
set_option maxRecDepth 131072
set_option maxHeartbeats 0
/-- Every entry in the literal destination shard retains its true part index. -/
theorem target_scope : Target0219.rows.all (fun e => decide (e.1.1 = 219)) = true := by decide +kernel

theorem partOK : CloudAdaptive.partOK mixedView stationaryView 219 := by
  intro k b hk found p w inside
  have atSource : SnapshotShard0219.source k = some b := by
    rw [← SnapshotShard0219.source_lookup k hk]
    exact found
  rcases IdentityPart0219.carries p w ⟨k,b,atSource,inside⟩ with high | ⟨j,z,hit,located⟩
  · exact .inl high
  · have mem := SparseInteger.lookup_mem Target0219.rows j z hit
    have hj : j.1 = 219 := of_decide_eq_true ((List.all_eq_true.mp target_scope) (j,z) mem)
    exact .inr ⟨j,z,by simpa [SnapshotShard0219.target_lookup j hj] using hit,located⟩
end FifthStrict.CloudRoute.Crop.HistoricalPart0219
