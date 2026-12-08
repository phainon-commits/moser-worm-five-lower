import Cloud.Route.SparseInteger
import Cloud.Route.Crop.SnapshotShard0928
import Cloud.Route.Crop.ShardAppliedLinksPart0928Block0000
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.SparsePart0928
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def changedRows : List CropIntegerSnapshot.Entry := ShardAppliedLinksPart0928Block0000.rows ++ []
def changed : Ledger := CropIntegerSnapshot.ledger changedRows
/-- Every actual source key resolves to the identical nine-dimensional source box. -/
theorem sourceCheck : SparseInteger.fastOverlaySubset SnapshotShard0928.sourceRows changedRows Target0928.rows = true := by native_decide

theorem changedCarries : SemanticRoute.Carries changed Target0928.ledger := by
  unfold changed changedRows
  apply SparseInteger.append_carries
  · exact ShardAppliedLinksPart0928Block0000.carries
  ·
    exact SparseInteger.empty_carries Target0928.ledger

/-- The entire numerical source shard routes to the same numerical target shard. -/
theorem carries : SemanticRoute.Carries SnapshotShard0928.source Target0928.ledger := by
  apply SparseInteger.sub_carries SnapshotShard0928.source changed Target0928.ledger
  · exact SparseInteger.checked_overlay_fast SnapshotShard0928.sourceRows changedRows Target0928.rows sourceCheck
  · exact changedCarries
end FifthStrict.CloudRoute.Crop.SparsePart0928
