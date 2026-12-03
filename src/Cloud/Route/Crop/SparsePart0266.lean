import Cloud.Route.SparseInteger
import Cloud.Route.Crop.SnapshotShard0266
import Cloud.Route.Crop.ShardAppliedLinksPart0266Block0000
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.SparsePart0266
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def changedRows : List CropIntegerSnapshot.Entry := ShardAppliedLinksPart0266Block0000.rows ++ []
def changed : Ledger := CropIntegerSnapshot.ledger changedRows
/-- Every actual source key resolves to the identical nine-dimensional source box. -/
theorem sourceCheck : SnapshotShard0266.sourceRows.all
    (fun e => decide (FifthStrict.SparseRoute.overlay changed Target0266.ledger e.1 = some e.2)) = true := by decide +kernel

theorem changedCarries : SemanticRoute.Carries changed Target0266.ledger := by
  unfold changed changedRows
  apply SparseInteger.append_carries
  · exact ShardAppliedLinksPart0266Block0000.carries
  ·
    exact SparseInteger.empty_carries Target0266.ledger

/-- The entire numerical source shard routes to the same numerical target shard. -/
theorem carries : SemanticRoute.Carries SnapshotShard0266.source Target0266.ledger := by
  apply SparseInteger.sub_carries SnapshotShard0266.source changed Target0266.ledger
  · exact SparseInteger.checked_subset SnapshotShard0266.sourceRows _ sourceCheck
  · exact changedCarries
end FifthStrict.CloudRoute.Crop.SparsePart0266
