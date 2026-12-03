import Cloud.Adaptive.Core
import Cloud.Route.Crop.IdentityPart0567
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.HistoricalPart0567
set_option maxRecDepth 131072
set_option maxHeartbeats 0
/-- Every entry in the literal destination shard retains its true part index. -/
theorem target_scope : Target0567.rows.all (fun e => decide (e.1.1 = 567)) = true := by decide +kernel

theorem partOK : CloudAdaptive.partOK mixedView stationaryView 567 := by
  intro k b hk found p w inside
  have atSource : SnapshotShard0567.source k = some b := by
    rw [← SnapshotShard0567.source_lookup k hk]
    exact found
  rcases IdentityPart0567.carries p w ⟨k,b,atSource,inside⟩ with high | ⟨j,z,hit,located⟩
  · exact .inl high
  · have mem := SparseInteger.lookup_mem Target0567.rows j z hit
    have hj : j.1 = 567 := of_decide_eq_true ((List.all_eq_true.mp target_scope) (j,z) mem)
    exact .inr ⟨j,z,by simpa [SnapshotShard0567.target_lookup j hj] using hit,located⟩
end FifthStrict.CloudRoute.Crop.HistoricalPart0567
