import Cloud.Route.SparseInteger
import Cloud.Route.Crop.SnapshotShard0364
import Cloud.Route.Crop.ShardAppliedLinksPart0364Block0000
import Cloud.Route.Crop.ShardAppliedLinksPart0364Block0001
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.SparsePart0364
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def changedRows : List CropIntegerSnapshot.Entry := ShardAppliedLinksPart0364Block0000.rows ++ (ShardAppliedLinksPart0364Block0001.rows ++ ([]))
def changed : Ledger := CropIntegerSnapshot.ledger changedRows
/-- Every actual source key resolves to the identical nine-dimensional source box. -/
theorem sourceCheck : SparseInteger.fastOverlaySubset SnapshotShard0364.sourceRows changedRows Target0364.rows = true := by native_decide

theorem changedCarries : SemanticRoute.Carries changed Target0364.ledger := by
  unfold changed changedRows
  apply SparseInteger.append_carries
  · exact ShardAppliedLinksPart0364Block0000.carries
  ·
    apply SparseInteger.append_carries
    · exact ShardAppliedLinksPart0364Block0001.carries
    ·
      exact SparseInteger.empty_carries Target0364.ledger

/-- The entire numerical source shard routes to the same numerical target shard. -/
theorem carries : SemanticRoute.Carries SnapshotShard0364.source Target0364.ledger := by
  apply SparseInteger.sub_carries SnapshotShard0364.source changed Target0364.ledger
  · exact SparseInteger.checked_overlay_fast SnapshotShard0364.sourceRows changedRows Target0364.rows sourceCheck
  · exact changedCarries
end FifthStrict.CloudRoute.Crop.SparsePart0364
