import Cloud.Route.SparseInteger
import Cloud.Route.Crop.SnapshotShard0337
import Cloud.Route.Crop.ShardAppliedLinksPart0337Block0000
import Cloud.Route.Crop.ShardAppliedLinksPart0337Block0001
import Cloud.Route.Crop.ShardAppliedLinksPart0337Block0002
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.SparsePart0337
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def changedRows : List CropIntegerSnapshot.Entry := ShardAppliedLinksPart0337Block0000.rows ++ (ShardAppliedLinksPart0337Block0001.rows ++ (ShardAppliedLinksPart0337Block0002.rows ++ ([])))
def changed : Ledger := CropIntegerSnapshot.ledger changedRows
/-- Every actual source key resolves to the identical nine-dimensional source box. -/
theorem sourceCheck : SparseInteger.fastOverlaySubset SnapshotShard0337.sourceRows changedRows Target0337.rows = true := by native_decide

theorem changedCarries : SemanticRoute.Carries changed Target0337.ledger := by
  unfold changed changedRows
  apply SparseInteger.append_carries
  · exact ShardAppliedLinksPart0337Block0000.carries
  ·
    apply SparseInteger.append_carries
    · exact ShardAppliedLinksPart0337Block0001.carries
    ·
      apply SparseInteger.append_carries
      · exact ShardAppliedLinksPart0337Block0002.carries
      ·
        exact SparseInteger.empty_carries Target0337.ledger

/-- The entire numerical source shard routes to the same numerical target shard. -/
theorem carries : SemanticRoute.Carries SnapshotShard0337.source Target0337.ledger := by
  apply SparseInteger.sub_carries SnapshotShard0337.source changed Target0337.ledger
  · exact SparseInteger.checked_overlay_fast SnapshotShard0337.sourceRows changedRows Target0337.rows sourceCheck
  · exact changedCarries
end FifthStrict.CloudRoute.Crop.SparsePart0337
