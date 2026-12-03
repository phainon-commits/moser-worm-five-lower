import Cloud.Route.SparseInteger
import Cloud.Route.Crop.SnapshotShard0834
import Cloud.Route.Crop.ShardAppliedLinksPart0834Block0000
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.SparsePart0834
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def changedRows : List CropIntegerSnapshot.Entry := ShardAppliedLinksPart0834Block0000.rows ++ []
def changed : Ledger := CropIntegerSnapshot.ledger changedRows
/-- Every actual source key resolves to the identical nine-dimensional source box. -/
theorem sourceCheck : SnapshotShard0834.sourceRows.all
    (fun e => decide (FifthStrict.SparseRoute.overlay changed Target0834.ledger e.1 = some e.2)) = true := by decide +kernel

theorem changedCarries : SemanticRoute.Carries changed Target0834.ledger := by
  unfold changed changedRows
  apply SparseInteger.append_carries
  · exact ShardAppliedLinksPart0834Block0000.carries
  ·
    exact SparseInteger.empty_carries Target0834.ledger

/-- The entire numerical source shard routes to the same numerical target shard. -/
theorem carries : SemanticRoute.Carries SnapshotShard0834.source Target0834.ledger := by
  apply SparseInteger.sub_carries SnapshotShard0834.source changed Target0834.ledger
  · exact SparseInteger.checked_subset SnapshotShard0834.sourceRows _ sourceCheck
  · exact changedCarries
end FifthStrict.CloudRoute.Crop.SparsePart0834
