import Cloud.Route.SparseInteger
import Cloud.Route.Crop.SnapshotShard1020
import Cloud.Route.Crop.ShardAppliedLinksPart1020Block0000
import Cloud.Route.Crop.ShardAppliedLinksPart1020Block0001
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.SparsePart1020
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def changedRows : List CropIntegerSnapshot.Entry := ShardAppliedLinksPart1020Block0000.rows ++ (ShardAppliedLinksPart1020Block0001.rows ++ ([]))
def changed : Ledger := CropIntegerSnapshot.ledger changedRows
/-- Every actual source key resolves to the identical nine-dimensional source box. -/
theorem sourceCheck : SparseInteger.fastOverlaySubset SnapshotShard1020.sourceRows changedRows Target1020.rows = true := by native_decide

theorem changedCarries : SemanticRoute.Carries changed Target1020.ledger := by
  unfold changed changedRows
  apply SparseInteger.append_carries
  · exact ShardAppliedLinksPart1020Block0000.carries
  ·
    apply SparseInteger.append_carries
    · exact ShardAppliedLinksPart1020Block0001.carries
    ·
      exact SparseInteger.empty_carries Target1020.ledger

/-- The entire numerical source shard routes to the same numerical target shard. -/
theorem carries : SemanticRoute.Carries SnapshotShard1020.source Target1020.ledger := by
  apply SparseInteger.sub_carries SnapshotShard1020.source changed Target1020.ledger
  · exact SparseInteger.checked_overlay_fast SnapshotShard1020.sourceRows changedRows Target1020.rows sourceCheck
  · exact changedCarries
end FifthStrict.CloudRoute.Crop.SparsePart1020
