import Cloud.Route.SparseInteger
import Cloud.Route.Crop.SnapshotShard0908
import Cloud.Route.Crop.ShardAppliedLinksPart0908Block0000
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.SparsePart0908
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def changedRows : List CropIntegerSnapshot.Entry := ShardAppliedLinksPart0908Block0000.rows ++ []
def changed : Ledger := CropIntegerSnapshot.ledger changedRows
/-- Every actual source key resolves to the identical nine-dimensional source box. -/
theorem sourceCheck : SparseInteger.fastOverlaySubset SnapshotShard0908.sourceRows changedRows Target0908.rows = true := by native_decide

theorem changedCarries : SemanticRoute.Carries changed Target0908.ledger := by
  unfold changed changedRows
  apply SparseInteger.append_carries
  · exact ShardAppliedLinksPart0908Block0000.carries
  ·
    exact SparseInteger.empty_carries Target0908.ledger

/-- The entire numerical source shard routes to the same numerical target shard. -/
theorem carries : SemanticRoute.Carries SnapshotShard0908.source Target0908.ledger := by
  apply SparseInteger.sub_carries SnapshotShard0908.source changed Target0908.ledger
  · exact SparseInteger.checked_overlay_fast SnapshotShard0908.sourceRows changedRows Target0908.rows sourceCheck
  · exact changedCarries
end FifthStrict.CloudRoute.Crop.SparsePart0908
