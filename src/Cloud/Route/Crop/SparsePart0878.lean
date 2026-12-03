import Cloud.Route.SparseInteger
import Cloud.Route.Crop.SnapshotShard0878
import Cloud.Route.Crop.ShardAppliedLinksPart0878Block0000
import Cloud.Route.Crop.ShardAppliedLinksPart0878Block0001
import Cloud.Route.Crop.ShardAppliedLinksPart0878Block0002
import Cloud.Route.Crop.ShardAppliedLinksPart0878Block0003
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.SparsePart0878
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def changedRows : List CropIntegerSnapshot.Entry := ShardAppliedLinksPart0878Block0000.rows ++ ShardAppliedLinksPart0878Block0001.rows ++ ShardAppliedLinksPart0878Block0002.rows ++ ShardAppliedLinksPart0878Block0003.rows ++ []
def changed : Ledger := CropIntegerSnapshot.ledger changedRows
/-- Every actual source key resolves to the identical nine-dimensional source box. -/
theorem sourceCheck : SnapshotShard0878.sourceRows.all
    (fun e => decide (FifthStrict.SparseRoute.overlay changed Target0878.ledger e.1 = some e.2)) = true := by decide +kernel

theorem changedCarries : SemanticRoute.Carries changed Target0878.ledger := by
  unfold changed changedRows
  apply SparseInteger.append_carries
  · exact ShardAppliedLinksPart0878Block0000.carries
  ·
    apply SparseInteger.append_carries
    · exact ShardAppliedLinksPart0878Block0001.carries
    ·
      apply SparseInteger.append_carries
      · exact ShardAppliedLinksPart0878Block0002.carries
      ·
        apply SparseInteger.append_carries
        · exact ShardAppliedLinksPart0878Block0003.carries
        ·
          exact SparseInteger.empty_carries Target0878.ledger

/-- The entire numerical source shard routes to the same numerical target shard. -/
theorem carries : SemanticRoute.Carries SnapshotShard0878.source Target0878.ledger := by
  apply SparseInteger.sub_carries SnapshotShard0878.source changed Target0878.ledger
  · exact SparseInteger.checked_subset SnapshotShard0878.sourceRows _ sourceCheck
  · exact changedCarries
end FifthStrict.CloudRoute.Crop.SparsePart0878
