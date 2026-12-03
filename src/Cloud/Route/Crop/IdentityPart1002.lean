import Cloud.Route.SparseInteger
import Cloud.Route.Crop.SnapshotShard1002
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.IdentityPart1002
set_option maxRecDepth 131072
set_option maxHeartbeats 0
/-- All source rows retain the identical key and closed box in the target. -/
theorem sourceCheck : SnapshotShard1002.sourceRows.all
    (fun e => decide (Target1002.ledger e.1 = some e.2)) = true := by decide +kernel

theorem carries : SemanticRoute.Carries SnapshotShard1002.source Target1002.ledger := by
  intro p w hit
  obtain ⟨k,b,found,inside⟩ := hit
  exact .inr ⟨k,b,SparseInteger.checked_subset SnapshotShard1002.sourceRows _ sourceCheck k b found,inside⟩
end FifthStrict.CloudRoute.Crop.IdentityPart1002
