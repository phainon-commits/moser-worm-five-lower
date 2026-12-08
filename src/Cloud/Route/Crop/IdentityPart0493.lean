import Cloud.Route.SparseInteger
import Cloud.Route.Crop.SnapshotShard0493
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.IdentityPart0493
set_option maxRecDepth 131072
set_option maxHeartbeats 0
/-- All source rows retain the identical key and closed box in the target. -/
theorem sourceCheck : SparseInteger.fastDirectSubset SnapshotShard0493.sourceRows Target0493.rows = true := by native_decide

theorem carries : SemanticRoute.Carries SnapshotShard0493.source Target0493.ledger := by
  intro p w hit
  obtain ⟨k,b,found,inside⟩ := hit
  exact .inr ⟨k,b,SparseInteger.checked_direct_fast SnapshotShard0493.sourceRows Target0493.rows sourceCheck k b found,inside⟩
end FifthStrict.CloudRoute.Crop.IdentityPart0493
