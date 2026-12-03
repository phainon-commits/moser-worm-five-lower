import Cloud.Route.SparseInteger
import Cloud.Route.Crop.SnapshotShard0882
import Cloud.Route.Crop.ShardAppliedLinksPart0882Block0000
import Cloud.Route.Crop.ShardAppliedLinksPart0882Block0001
import Cloud.Route.Crop.ShardAppliedLinksPart0882Block0002
import Cloud.Route.Crop.ShardAppliedLinksPart0882Block0003
import Cloud.Route.Crop.ShardAppliedLinksPart0882Block0004
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.SparsePart0882
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def changedRows : List CropIntegerSnapshot.Entry := ShardAppliedLinksPart0882Block0000.rows ++ ShardAppliedLinksPart0882Block0001.rows ++ ShardAppliedLinksPart0882Block0002.rows ++ ShardAppliedLinksPart0882Block0003.rows ++ ShardAppliedLinksPart0882Block0004.rows ++ []
def changed : Ledger := CropIntegerSnapshot.ledger changedRows
/-- Every actual source key resolves to the identical nine-dimensional source box. -/
theorem sourceCheck : SnapshotShard0882.sourceRows.all
    (fun e => decide (FifthStrict.SparseRoute.overlay changed Target0882.ledger e.1 = some e.2)) = true := by decide +kernel

theorem changedCarries : SemanticRoute.Carries changed Target0882.ledger := by
  unfold changed changedRows
  apply SparseInteger.append_carries
  · exact ShardAppliedLinksPart0882Block0000.carries
  ·
    apply SparseInteger.append_carries
    · exact ShardAppliedLinksPart0882Block0001.carries
    ·
      apply SparseInteger.append_carries
      · exact ShardAppliedLinksPart0882Block0002.carries
      ·
        apply SparseInteger.append_carries
        · exact ShardAppliedLinksPart0882Block0003.carries
        ·
          apply SparseInteger.append_carries
          · exact ShardAppliedLinksPart0882Block0004.carries
          ·
            exact SparseInteger.empty_carries Target0882.ledger

/-- The entire numerical source shard routes to the same numerical target shard. -/
theorem carries : SemanticRoute.Carries SnapshotShard0882.source Target0882.ledger := by
  apply SparseInteger.sub_carries SnapshotShard0882.source changed Target0882.ledger
  · exact SparseInteger.checked_subset SnapshotShard0882.sourceRows _ sourceCheck
  · exact changedCarries
end FifthStrict.CloudRoute.Crop.SparsePart0882
