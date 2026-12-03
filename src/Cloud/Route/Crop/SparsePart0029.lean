import Cloud.Route.SparseInteger
import Cloud.Route.Crop.SnapshotShard0029
import Cloud.Route.Crop.ShardAppliedLinksPart0029Block0000
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.SparsePart0029
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def changedRows : List CropIntegerSnapshot.Entry := ShardAppliedLinksPart0029Block0000.rows ++ []
def changed : Ledger := CropIntegerSnapshot.ledger changedRows
/-- Every actual source key resolves to the identical nine-dimensional source box. -/
theorem sourceCheck : SnapshotShard0029.sourceRows.all
    (fun e => decide (FifthStrict.SparseRoute.overlay changed Target0029.ledger e.1 = some e.2)) = true := by decide +kernel

theorem changedCarries : SemanticRoute.Carries changed Target0029.ledger := by
  unfold changed changedRows
  apply SparseInteger.append_carries
  · exact ShardAppliedLinksPart0029Block0000.carries
  ·
    exact SparseInteger.empty_carries Target0029.ledger

/-- The entire numerical source shard routes to the same numerical target shard. -/
theorem carries : SemanticRoute.Carries SnapshotShard0029.source Target0029.ledger := by
  apply SparseInteger.sub_carries SnapshotShard0029.source changed Target0029.ledger
  · exact SparseInteger.checked_subset SnapshotShard0029.sourceRows _ sourceCheck
  · exact changedCarries
end FifthStrict.CloudRoute.Crop.SparsePart0029
