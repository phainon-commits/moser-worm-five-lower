import Cloud.Adaptive.Core
import Cloud.Route.Crop.IdentityPart0574
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.HistoricalPart0574
set_option maxRecDepth 131072
set_option maxHeartbeats 0
/-- Every entry in the literal destination shard retains its true part index. -/
theorem target_scope : Target0574.rows.all (fun e => decide (e.1.1 = 574)) = true := by decide +kernel

theorem partOK : CloudAdaptive.partOK mixedView stationaryView 574 := by
  intro k b hk found p w inside
  have atSource : SnapshotShard0574.source k = some b := by
    rw [← SnapshotShard0574.source_lookup k hk]
    exact found
  rcases IdentityPart0574.carries p w ⟨k,b,atSource,inside⟩ with high | ⟨j,z,hit,located⟩
  · exact .inl high
  · have mem := SparseInteger.lookup_mem Target0574.rows j z hit
    have hj : j.1 = 574 := of_decide_eq_true ((List.all_eq_true.mp target_scope) (j,z) mem)
    exact .inr ⟨j,z,by simpa [SnapshotShard0574.target_lookup j hj] using hit,located⟩
end FifthStrict.CloudRoute.Crop.HistoricalPart0574
