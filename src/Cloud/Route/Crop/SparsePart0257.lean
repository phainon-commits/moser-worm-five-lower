import Cloud.Route.SparseInteger
import Cloud.Route.Crop.SnapshotShard0257
import Cloud.Route.Crop.ShardAppliedLinksPart0257Block0000
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.SparsePart0257
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def changedRows : List CropIntegerSnapshot.Entry := ShardAppliedLinksPart0257Block0000.rows ++ []
def changed : Ledger := CropIntegerSnapshot.ledger changedRows
/-- Every actual source key resolves to the identical nine-dimensional source box. -/
theorem sourceCheck : SnapshotShard0257.sourceRows.all
    (fun e => decide (FifthStrict.SparseRoute.overlay changed Target0257.ledger e.1 = some e.2)) = true := by decide +kernel

theorem changedCarries : SemanticRoute.Carries changed Target0257.ledger := by
  unfold changed changedRows
  apply SparseInteger.append_carries
  · exact ShardAppliedLinksPart0257Block0000.carries
  ·
    exact SparseInteger.empty_carries Target0257.ledger

/-- The entire numerical source shard routes to the same numerical target shard. -/
theorem carries : SemanticRoute.Carries SnapshotShard0257.source Target0257.ledger := by
  apply SparseInteger.sub_carries SnapshotShard0257.source changed Target0257.ledger
  · exact SparseInteger.checked_subset SnapshotShard0257.sourceRows _ sourceCheck
  · exact changedCarries
end FifthStrict.CloudRoute.Crop.SparsePart0257
