import Cloud.Route.SparseInteger
import Cloud.Route.Crop.SnapshotShard0264
import Cloud.Route.Crop.ShardAppliedLinksPart0264Block0000
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.SparsePart0264
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def changedRows : List CropIntegerSnapshot.Entry := ShardAppliedLinksPart0264Block0000.rows ++ []
def changed : Ledger := CropIntegerSnapshot.ledger changedRows
/-- Every actual source key resolves to the identical nine-dimensional source box. -/
theorem sourceCheck : SnapshotShard0264.sourceRows.all
    (fun e => decide (FifthStrict.SparseRoute.overlay changed Target0264.ledger e.1 = some e.2)) = true := by decide +kernel

theorem changedCarries : SemanticRoute.Carries changed Target0264.ledger := by
  unfold changed changedRows
  apply SparseInteger.append_carries
  · exact ShardAppliedLinksPart0264Block0000.carries
  ·
    exact SparseInteger.empty_carries Target0264.ledger

/-- The entire numerical source shard routes to the same numerical target shard. -/
theorem carries : SemanticRoute.Carries SnapshotShard0264.source Target0264.ledger := by
  apply SparseInteger.sub_carries SnapshotShard0264.source changed Target0264.ledger
  · exact SparseInteger.checked_subset SnapshotShard0264.sourceRows _ sourceCheck
  · exact changedCarries
end FifthStrict.CloudRoute.Crop.SparsePart0264
