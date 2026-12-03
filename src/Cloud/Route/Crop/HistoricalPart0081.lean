import Cloud.Adaptive.Core
import Cloud.Route.Crop.SparsePart0081
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.HistoricalPart0081
set_option maxRecDepth 131072
set_option maxHeartbeats 0
/-- Every entry in the literal destination shard retains its true part index. -/
theorem target_scope : Target0081.rows.all (fun e => decide (e.1.1 = 81)) = true := by decide +kernel

theorem partOK : CloudAdaptive.partOK mixedView stationaryView 81 := by
  intro k b hk found p w inside
  have atSource : SnapshotShard0081.source k = some b := by
    rw [← SnapshotShard0081.source_lookup k hk]
    exact found
  rcases SparsePart0081.carries p w ⟨k,b,atSource,inside⟩ with high | ⟨j,z,hit,located⟩
  · exact .inl high
  · have mem := SparseInteger.lookup_mem Target0081.rows j z hit
    have hj : j.1 = 81 := of_decide_eq_true ((List.all_eq_true.mp target_scope) (j,z) mem)
    exact .inr ⟨j,z,by simpa [SnapshotShard0081.target_lookup j hj] using hit,located⟩
end FifthStrict.CloudRoute.Crop.HistoricalPart0081
