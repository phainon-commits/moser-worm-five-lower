import Cloud.Route.SparseInteger
import Cloud.Route.Crop.SnapshotShard0906
import Cloud.Route.Crop.ShardAppliedLinksPart0906Block0000
import Cloud.Route.Crop.ShardAppliedLinksPart0906Block0001
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.SparsePart0906
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def changedRows : List CropIntegerSnapshot.Entry := ShardAppliedLinksPart0906Block0000.rows ++ ShardAppliedLinksPart0906Block0001.rows ++ []
def changed : Ledger := CropIntegerSnapshot.ledger changedRows
/-- Every actual source key resolves to the identical nine-dimensional source box. -/
theorem sourceCheck : SnapshotShard0906.sourceRows.all
    (fun e => decide (FifthStrict.SparseRoute.overlay changed Target0906.ledger e.1 = some e.2)) = true := by decide +kernel

theorem changedCarries : SemanticRoute.Carries changed Target0906.ledger := by
  unfold changed changedRows
  apply SparseInteger.append_carries
  · exact ShardAppliedLinksPart0906Block0000.carries
  ·
    apply SparseInteger.append_carries
    · exact ShardAppliedLinksPart0906Block0001.carries
    ·
      exact SparseInteger.empty_carries Target0906.ledger

/-- The entire numerical source shard routes to the same numerical target shard. -/
theorem carries : SemanticRoute.Carries SnapshotShard0906.source Target0906.ledger := by
  apply SparseInteger.sub_carries SnapshotShard0906.source changed Target0906.ledger
  · exact SparseInteger.checked_subset SnapshotShard0906.sourceRows _ sourceCheck
  · exact changedCarries
end FifthStrict.CloudRoute.Crop.SparsePart0906
