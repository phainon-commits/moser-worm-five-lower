import Cloud.Route.SparseInteger
import Cloud.Route.Crop.SnapshotShard0593
import Cloud.Route.Crop.ShardAppliedLinksPart0593Block0000
import Cloud.Route.Crop.ShardAppliedLinksPart0593Block0001
import Cloud.Route.Crop.ShardAppliedLinksPart0593Block0002
import Cloud.Route.Crop.ShardAppliedLinksPart0593Block0003
import Cloud.Route.Crop.ShardAppliedLinksPart0593Block0004
import Cloud.Route.Crop.ShardAppliedLinksPart0593Block0005
import Cloud.Route.Crop.ShardAppliedLinksPart0593Block0006
import Cloud.Route.Crop.ShardAppliedLinksPart0593Block0007
import Cloud.Route.Crop.ShardAppliedLinksPart0593Block0008
import Cloud.Route.Crop.ShardAppliedLinksPart0593Block0009
import Cloud.Route.Crop.ShardAppliedLinksPart0593Block0010
import Cloud.Route.Crop.ShardAppliedLinksPart0593Block0011
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.SparsePart0593
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def changedRows : List CropIntegerSnapshot.Entry := ShardAppliedLinksPart0593Block0000.rows ++ (ShardAppliedLinksPart0593Block0001.rows ++ (ShardAppliedLinksPart0593Block0002.rows ++ (ShardAppliedLinksPart0593Block0003.rows ++ (ShardAppliedLinksPart0593Block0004.rows ++ (ShardAppliedLinksPart0593Block0005.rows ++ (ShardAppliedLinksPart0593Block0006.rows ++ (ShardAppliedLinksPart0593Block0007.rows ++ (ShardAppliedLinksPart0593Block0008.rows ++ (ShardAppliedLinksPart0593Block0009.rows ++ (ShardAppliedLinksPart0593Block0010.rows ++ (ShardAppliedLinksPart0593Block0011.rows ++ ([]))))))))))))
def changed : Ledger := CropIntegerSnapshot.ledger changedRows
/-- Every actual source key resolves to the identical nine-dimensional source box. -/
theorem sourceCheck : SparseInteger.fastOverlaySubset SnapshotShard0593.sourceRows changedRows Target0593.rows = true := by native_decide

theorem changedCarries : SemanticRoute.Carries changed Target0593.ledger := by
  unfold changed changedRows
  apply SparseInteger.append_carries
  · exact ShardAppliedLinksPart0593Block0000.carries
  ·
    apply SparseInteger.append_carries
    · exact ShardAppliedLinksPart0593Block0001.carries
    ·
      apply SparseInteger.append_carries
      · exact ShardAppliedLinksPart0593Block0002.carries
      ·
        apply SparseInteger.append_carries
        · exact ShardAppliedLinksPart0593Block0003.carries
        ·
          apply SparseInteger.append_carries
          · exact ShardAppliedLinksPart0593Block0004.carries
          ·
            apply SparseInteger.append_carries
            · exact ShardAppliedLinksPart0593Block0005.carries
            ·
              apply SparseInteger.append_carries
              · exact ShardAppliedLinksPart0593Block0006.carries
              ·
                apply SparseInteger.append_carries
                · exact ShardAppliedLinksPart0593Block0007.carries
                ·
                  apply SparseInteger.append_carries
                  · exact ShardAppliedLinksPart0593Block0008.carries
                  ·
                    apply SparseInteger.append_carries
                    · exact ShardAppliedLinksPart0593Block0009.carries
                    ·
                      apply SparseInteger.append_carries
                      · exact ShardAppliedLinksPart0593Block0010.carries
                      ·
                        apply SparseInteger.append_carries
                        · exact ShardAppliedLinksPart0593Block0011.carries
                        ·
                          exact SparseInteger.empty_carries Target0593.ledger

/-- The entire numerical source shard routes to the same numerical target shard. -/
theorem carries : SemanticRoute.Carries SnapshotShard0593.source Target0593.ledger := by
  apply SparseInteger.sub_carries SnapshotShard0593.source changed Target0593.ledger
  · exact SparseInteger.checked_overlay_fast SnapshotShard0593.sourceRows changedRows Target0593.rows sourceCheck
  · exact changedCarries
end FifthStrict.CloudRoute.Crop.SparsePart0593
