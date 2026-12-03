import Cloud.Adaptive.Core
import Cloud.Route.Crop.IdentityPart0706
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.HistoricalPart0706
set_option maxRecDepth 131072
set_option maxHeartbeats 0
/-- Every entry in the literal destination shard retains its true part index. -/
theorem target_scope : Target0706.rows.all (fun e => decide (e.1.1 = 706)) = true := by decide +kernel

theorem partOK : CloudAdaptive.partOK mixedView stationaryView 706 := by
  intro k b hk found p w inside
  have atSource : SnapshotShard0706.source k = some b := by
    rw [← SnapshotShard0706.source_lookup k hk]
    exact found
  rcases IdentityPart0706.carries p w ⟨k,b,atSource,inside⟩ with high | ⟨j,z,hit,located⟩
  · exact .inl high
  · have mem := SparseInteger.lookup_mem Target0706.rows j z hit
    have hj : j.1 = 706 := of_decide_eq_true ((List.all_eq_true.mp target_scope) (j,z) mem)
    exact .inr ⟨j,z,by simpa [SnapshotShard0706.target_lookup j hj] using hit,located⟩
end FifthStrict.CloudRoute.Crop.HistoricalPart0706
