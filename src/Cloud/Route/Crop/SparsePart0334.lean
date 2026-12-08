import Cloud.Route.SparseInteger
import Cloud.Route.Crop.SnapshotShard0334
import Cloud.Route.Crop.ShardAppliedLinksPart0334Block0000
import Cloud.Route.Crop.ShardAppliedLinksPart0334Block0001
import Cloud.Route.Crop.ShardAppliedLinksPart0334Block0002
import Cloud.Route.Crop.ShardAppliedLinksPart0334Block0003
import Cloud.Route.Crop.ShardAppliedLinksPart0334Block0004
import Cloud.Route.Crop.ShardAppliedLinksPart0334Block0005
import Cloud.Route.Crop.ShardAppliedLinksPart0334Block0006
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.SparsePart0334
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def changedRows : List CropIntegerSnapshot.Entry := ShardAppliedLinksPart0334Block0000.rows ++ (ShardAppliedLinksPart0334Block0001.rows ++ (ShardAppliedLinksPart0334Block0002.rows ++ (ShardAppliedLinksPart0334Block0003.rows ++ (ShardAppliedLinksPart0334Block0004.rows ++ (ShardAppliedLinksPart0334Block0005.rows ++ (ShardAppliedLinksPart0334Block0006.rows ++ ([])))))))
def changed : Ledger := CropIntegerSnapshot.ledger changedRows
/-- Every actual source key resolves to the identical nine-dimensional source box. -/
theorem sourceCheck : SparseInteger.fastOverlaySubset SnapshotShard0334.sourceRows changedRows Target0334.rows = true := by native_decide

theorem changedCarries : SemanticRoute.Carries changed Target0334.ledger := by
  unfold changed changedRows
  apply SparseInteger.append_carries
  · exact ShardAppliedLinksPart0334Block0000.carries
  ·
    apply SparseInteger.append_carries
    · exact ShardAppliedLinksPart0334Block0001.carries
    ·
      apply SparseInteger.append_carries
      · exact ShardAppliedLinksPart0334Block0002.carries
      ·
        apply SparseInteger.append_carries
        · exact ShardAppliedLinksPart0334Block0003.carries
        ·
          apply SparseInteger.append_carries
          · exact ShardAppliedLinksPart0334Block0004.carries
          ·
            apply SparseInteger.append_carries
            · exact ShardAppliedLinksPart0334Block0005.carries
            ·
              apply SparseInteger.append_carries
              · exact ShardAppliedLinksPart0334Block0006.carries
              ·
                exact SparseInteger.empty_carries Target0334.ledger

/-- The entire numerical source shard routes to the same numerical target shard. -/
theorem carries : SemanticRoute.Carries SnapshotShard0334.source Target0334.ledger := by
  apply SparseInteger.sub_carries SnapshotShard0334.source changed Target0334.ledger
  · exact SparseInteger.checked_overlay_fast SnapshotShard0334.sourceRows changedRows Target0334.rows sourceCheck
  · exact changedCarries
end FifthStrict.CloudRoute.Crop.SparsePart0334
