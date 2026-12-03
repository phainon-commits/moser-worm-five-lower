import Cloud.Route.SparseInteger
import Cloud.Route.Crop.SnapshotShard0992
import Cloud.Route.Crop.ShardAppliedLinksPart0992Block0000
import Cloud.Route.Crop.ShardAppliedLinksPart0992Block0001
import Cloud.Route.Crop.ShardAppliedLinksPart0992Block0002
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.SparsePart0992
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def changedRows : List CropIntegerSnapshot.Entry := ShardAppliedLinksPart0992Block0000.rows ++ ShardAppliedLinksPart0992Block0001.rows ++ ShardAppliedLinksPart0992Block0002.rows ++ []
def changed : Ledger := CropIntegerSnapshot.ledger changedRows
/-- Every actual source key resolves to the identical nine-dimensional source box. -/
theorem sourceCheck : SnapshotShard0992.sourceRows.all
    (fun e => decide (FifthStrict.SparseRoute.overlay changed Target0992.ledger e.1 = some e.2)) = true := by decide +kernel

theorem changedCarries : SemanticRoute.Carries changed Target0992.ledger := by
  unfold changed changedRows
  apply SparseInteger.append_carries
  · exact ShardAppliedLinksPart0992Block0000.carries
  ·
    apply SparseInteger.append_carries
    · exact ShardAppliedLinksPart0992Block0001.carries
    ·
      apply SparseInteger.append_carries
      · exact ShardAppliedLinksPart0992Block0002.carries
      ·
        exact SparseInteger.empty_carries Target0992.ledger

/-- The entire numerical source shard routes to the same numerical target shard. -/
theorem carries : SemanticRoute.Carries SnapshotShard0992.source Target0992.ledger := by
  apply SparseInteger.sub_carries SnapshotShard0992.source changed Target0992.ledger
  · exact SparseInteger.checked_subset SnapshotShard0992.sourceRows _ sourceCheck
  · exact changedCarries
end FifthStrict.CloudRoute.Crop.SparsePart0992
