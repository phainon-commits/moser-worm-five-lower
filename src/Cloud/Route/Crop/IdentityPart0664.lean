import Cloud.Route.SparseInteger
import Cloud.Route.Crop.SnapshotShard0664
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.IdentityPart0664
set_option maxRecDepth 131072
set_option maxHeartbeats 0
/-- All source rows retain the identical key and closed box in the target. -/
theorem sourceCheck : SparseInteger.fastDirectSubset SnapshotShard0664.sourceRows Target0664.rows = true := by native_decide

theorem carries : SemanticRoute.Carries SnapshotShard0664.source Target0664.ledger := by
  intro p w hit
  obtain ⟨k,b,found,inside⟩ := hit
  exact .inr ⟨k,b,SparseInteger.checked_direct_fast SnapshotShard0664.sourceRows Target0664.rows sourceCheck k b found,inside⟩
end FifthStrict.CloudRoute.Crop.IdentityPart0664
