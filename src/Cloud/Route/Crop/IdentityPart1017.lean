import Cloud.Route.SparseInteger
import Cloud.Route.Crop.SnapshotShard1017
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.IdentityPart1017
set_option maxRecDepth 131072
set_option maxHeartbeats 0
/-- All source rows retain the identical key and closed box in the target. -/
theorem sourceCheck : SparseInteger.fastDirectSubset SnapshotShard1017.sourceRows Target1017.rows = true := by native_decide

theorem carries : SemanticRoute.Carries SnapshotShard1017.source Target1017.ledger := by
  intro p w hit
  obtain ⟨k,b,found,inside⟩ := hit
  exact .inr ⟨k,b,SparseInteger.checked_direct_fast SnapshotShard1017.sourceRows Target1017.rows sourceCheck k b found,inside⟩
end FifthStrict.CloudRoute.Crop.IdentityPart1017
