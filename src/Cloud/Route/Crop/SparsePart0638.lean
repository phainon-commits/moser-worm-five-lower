import Cloud.Route.SparseInteger
import Cloud.Route.Crop.SnapshotShard0638
import Cloud.Route.Crop.ShardAppliedLinksPart0638Block0000
import Cloud.Route.Crop.ShardAppliedLinksPart0638Block0001
import Cloud.Route.Crop.ShardAppliedLinksPart0638Block0002
import Cloud.Route.Crop.ShardAppliedLinksPart0638Block0003
import Cloud.Route.Crop.ShardAppliedLinksPart0638Block0004
import Cloud.Route.Crop.ShardAppliedLinksPart0638Block0005
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.SparsePart0638
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def changedRows : List CropIntegerSnapshot.Entry := ShardAppliedLinksPart0638Block0000.rows ++ (ShardAppliedLinksPart0638Block0001.rows ++ (ShardAppliedLinksPart0638Block0002.rows ++ (ShardAppliedLinksPart0638Block0003.rows ++ (ShardAppliedLinksPart0638Block0004.rows ++ (ShardAppliedLinksPart0638Block0005.rows ++ ([]))))))
def changed : Ledger := CropIntegerSnapshot.ledger changedRows
/-- Every actual source key resolves to the identical nine-dimensional source box. -/
theorem sourceCheck : SparseInteger.fastOverlaySubset SnapshotShard0638.sourceRows changedRows Target0638.rows = true := by native_decide

theorem changedCarries : SemanticRoute.Carries changed Target0638.ledger := by
  unfold changed changedRows
  apply SparseInteger.append_carries
  · exact ShardAppliedLinksPart0638Block0000.carries
  ·
    apply SparseInteger.append_carries
    · exact ShardAppliedLinksPart0638Block0001.carries
    ·
      apply SparseInteger.append_carries
      · exact ShardAppliedLinksPart0638Block0002.carries
      ·
        apply SparseInteger.append_carries
        · exact ShardAppliedLinksPart0638Block0003.carries
        ·
          apply SparseInteger.append_carries
          · exact ShardAppliedLinksPart0638Block0004.carries
          ·
            apply SparseInteger.append_carries
            · exact ShardAppliedLinksPart0638Block0005.carries
            ·
              exact SparseInteger.empty_carries Target0638.ledger

/-- The entire numerical source shard routes to the same numerical target shard. -/
theorem carries : SemanticRoute.Carries SnapshotShard0638.source Target0638.ledger := by
  apply SparseInteger.sub_carries SnapshotShard0638.source changed Target0638.ledger
  · exact SparseInteger.checked_overlay_fast SnapshotShard0638.sourceRows changedRows Target0638.rows sourceCheck
  · exact changedCarries
end FifthStrict.CloudRoute.Crop.SparsePart0638
