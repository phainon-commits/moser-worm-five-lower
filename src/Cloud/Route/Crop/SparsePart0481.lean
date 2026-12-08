import Cloud.Route.SparseInteger
import Cloud.Route.Crop.SnapshotShard0481
import Cloud.Route.Crop.ShardAppliedLinksPart0481Block0000
import Cloud.Route.Crop.ShardAppliedLinksPart0481Block0001
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.SparsePart0481
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def changedRows : List CropIntegerSnapshot.Entry := ShardAppliedLinksPart0481Block0000.rows ++ (ShardAppliedLinksPart0481Block0001.rows ++ ([]))
def changed : Ledger := CropIntegerSnapshot.ledger changedRows
/-- Every actual source key resolves to the identical nine-dimensional source box. -/
theorem sourceCheck : SparseInteger.fastOverlaySubset SnapshotShard0481.sourceRows changedRows Target0481.rows = true := by native_decide

theorem changedCarries : SemanticRoute.Carries changed Target0481.ledger := by
  unfold changed changedRows
  apply SparseInteger.append_carries
  · exact ShardAppliedLinksPart0481Block0000.carries
  ·
    apply SparseInteger.append_carries
    · exact ShardAppliedLinksPart0481Block0001.carries
    ·
      exact SparseInteger.empty_carries Target0481.ledger

/-- The entire numerical source shard routes to the same numerical target shard. -/
theorem carries : SemanticRoute.Carries SnapshotShard0481.source Target0481.ledger := by
  apply SparseInteger.sub_carries SnapshotShard0481.source changed Target0481.ledger
  · exact SparseInteger.checked_overlay_fast SnapshotShard0481.sourceRows changedRows Target0481.rows sourceCheck
  · exact changedCarries
end FifthStrict.CloudRoute.Crop.SparsePart0481
