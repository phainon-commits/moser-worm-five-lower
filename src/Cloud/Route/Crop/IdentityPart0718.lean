import Cloud.Route.SparseInteger
import Cloud.Route.Crop.SnapshotShard0718
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.IdentityPart0718
set_option maxRecDepth 131072
set_option maxHeartbeats 0
/-- All source rows retain the identical key and closed box in the target. -/
theorem sourceCheck : SnapshotShard0718.sourceRows.all
    (fun e => decide (Target0718.ledger e.1 = some e.2)) = true := by decide +kernel

theorem carries : SemanticRoute.Carries SnapshotShard0718.source Target0718.ledger := by
  intro p w hit
  obtain ⟨k,b,found,inside⟩ := hit
  exact .inr ⟨k,b,SparseInteger.checked_subset SnapshotShard0718.sourceRows _ sourceCheck k b found,inside⟩
end FifthStrict.CloudRoute.Crop.IdentityPart0718
