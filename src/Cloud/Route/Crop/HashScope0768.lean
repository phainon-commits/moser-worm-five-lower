import Cloud.Adaptive.Core
import Cloud.Route.SparseInteger
import Cloud.Route.Crop.SnapshotShard0768
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.HashScope0768
set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem target_scope : Target0768.rows.all (fun e => decide (e.1.1 = 768)) = true := by decide +kernel

theorem toSnapshot (p : Placement) (hit : member (nativeCoord p) Target0768.ledger) : stationaryView.has (nativeCoord p) := by
  obtain ⟨k,b,found,inside⟩ := hit
  have mem := SparseInteger.lookup_mem Target0768.rows k b found
  have hk : k.1 = 768 := of_decide_eq_true ((List.all_eq_true.mp target_scope) (k,b) mem)
  exact ⟨k,b,by simpa [SnapshotShard0768.target_lookup k hk] using found,inside⟩
end FifthStrict.CloudRoute.Crop.HashScope0768
