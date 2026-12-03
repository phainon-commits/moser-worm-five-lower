import Cloud.Adaptive.Core
import Cloud.Route.SparseInteger
import Cloud.Route.Crop.SnapshotShard0270
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.HashScope0270
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem target_scope : Target0270.rows.all (fun e => decide (e.1.1 = 270)) = true := by decide +kernel

theorem toSnapshot (p : Placement) (hit : member (nativeCoord p) Target0270.ledger) : stationaryView.has (nativeCoord p) := by
  obtain ⟨k,b,found,inside⟩ := hit
  have mem := SparseInteger.lookup_mem Target0270.rows k b found
  have hk : k.1 = 270 := of_decide_eq_true ((List.all_eq_true.mp target_scope) (k,b) mem)
  exact ⟨k,b,by simpa [SnapshotShard0270.target_lookup k hk] using found,inside⟩
end FifthStrict.CloudRoute.Crop.HashScope0270
