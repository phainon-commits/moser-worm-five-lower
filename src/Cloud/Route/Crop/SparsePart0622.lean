import Cloud.Route.SparseInteger
import Cloud.Route.Crop.SnapshotShard0622
import Cloud.Route.Crop.ShardAppliedLinksPart0622Block0000
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.SparsePart0622
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def changedRows : List CropIntegerSnapshot.Entry := ShardAppliedLinksPart0622Block0000.rows ++ []
def changed : Ledger := CropIntegerSnapshot.ledger changedRows
/-- Every actual source key resolves to the identical nine-dimensional source box. -/
theorem sourceCheck : SnapshotShard0622.sourceRows.all
    (fun e => decide (FifthStrict.SparseRoute.overlay changed Target0622.ledger e.1 = some e.2)) = true := by decide +kernel

theorem changedCarries : SemanticRoute.Carries changed Target0622.ledger := by
  unfold changed changedRows
  apply SparseInteger.append_carries
  · exact ShardAppliedLinksPart0622Block0000.carries
  ·
    exact SparseInteger.empty_carries Target0622.ledger

/-- The entire numerical source shard routes to the same numerical target shard. -/
theorem carries : SemanticRoute.Carries SnapshotShard0622.source Target0622.ledger := by
  apply SparseInteger.sub_carries SnapshotShard0622.source changed Target0622.ledger
  · exact SparseInteger.checked_subset SnapshotShard0622.sourceRows _ sourceCheck
  · exact changedCarries
end FifthStrict.CloudRoute.Crop.SparsePart0622
