import Cloud.Route.SparseInteger
import Cloud.Route.Crop.SnapshotShard0525
import Cloud.Route.Crop.ShardAppliedLinksPart0525Block0000
import Cloud.Route.Crop.ShardAppliedLinksPart0525Block0001
import Cloud.Route.Crop.ShardAppliedLinksPart0525Block0002
import Cloud.Route.Crop.ShardAppliedLinksPart0525Block0003
import Cloud.Route.Crop.ShardAppliedLinksPart0525Block0004
import Cloud.Route.Crop.ShardAppliedLinksPart0525Block0005
import Cloud.Route.Crop.ShardAppliedLinksPart0525Block0006
import Cloud.Route.Crop.ShardAppliedLinksPart0525Block0007
import Cloud.Route.Crop.ShardAppliedLinksPart0525Block0008
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.SparsePart0525
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def changedRows : List CropIntegerSnapshot.Entry := ShardAppliedLinksPart0525Block0000.rows ++ (ShardAppliedLinksPart0525Block0001.rows ++ (ShardAppliedLinksPart0525Block0002.rows ++ (ShardAppliedLinksPart0525Block0003.rows ++ (ShardAppliedLinksPart0525Block0004.rows ++ (ShardAppliedLinksPart0525Block0005.rows ++ (ShardAppliedLinksPart0525Block0006.rows ++ (ShardAppliedLinksPart0525Block0007.rows ++ (ShardAppliedLinksPart0525Block0008.rows ++ ([])))))))))
def changed : Ledger := CropIntegerSnapshot.ledger changedRows
/-- Every actual source key resolves to the identical nine-dimensional source box. -/
theorem sourceCheck : SparseInteger.fastOverlaySubset SnapshotShard0525.sourceRows changedRows Target0525.rows = true := by native_decide

theorem changedCarries : SemanticRoute.Carries changed Target0525.ledger := by
  unfold changed changedRows
  apply SparseInteger.append_carries
  · exact ShardAppliedLinksPart0525Block0000.carries
  ·
    apply SparseInteger.append_carries
    · exact ShardAppliedLinksPart0525Block0001.carries
    ·
      apply SparseInteger.append_carries
      · exact ShardAppliedLinksPart0525Block0002.carries
      ·
        apply SparseInteger.append_carries
        · exact ShardAppliedLinksPart0525Block0003.carries
        ·
          apply SparseInteger.append_carries
          · exact ShardAppliedLinksPart0525Block0004.carries
          ·
            apply SparseInteger.append_carries
            · exact ShardAppliedLinksPart0525Block0005.carries
            ·
              apply SparseInteger.append_carries
              · exact ShardAppliedLinksPart0525Block0006.carries
              ·
                apply SparseInteger.append_carries
                · exact ShardAppliedLinksPart0525Block0007.carries
                ·
                  apply SparseInteger.append_carries
                  · exact ShardAppliedLinksPart0525Block0008.carries
                  ·
                    exact SparseInteger.empty_carries Target0525.ledger

/-- The entire numerical source shard routes to the same numerical target shard. -/
theorem carries : SemanticRoute.Carries SnapshotShard0525.source Target0525.ledger := by
  apply SparseInteger.sub_carries SnapshotShard0525.source changed Target0525.ledger
  · exact SparseInteger.checked_overlay_fast SnapshotShard0525.sourceRows changedRows Target0525.rows sourceCheck
  · exact changedCarries
end FifthStrict.CloudRoute.Crop.SparsePart0525
