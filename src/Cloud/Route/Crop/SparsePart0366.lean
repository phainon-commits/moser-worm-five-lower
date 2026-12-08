import Cloud.Route.SparseInteger
import Cloud.Route.Crop.SnapshotShard0366
import Cloud.Route.Crop.ShardAppliedLinksPart0366Block0000
import Cloud.Route.Crop.ShardAppliedLinksPart0366Block0001
import Cloud.Route.Crop.ShardAppliedLinksPart0366Block0002
import Cloud.Route.Crop.ShardAppliedLinksPart0366Block0003
import Cloud.Route.Crop.ShardAppliedLinksPart0366Block0004
import Cloud.Route.Crop.ShardAppliedLinksPart0366Block0005
import Cloud.Route.Crop.ShardAppliedLinksPart0366Block0006
import Cloud.Route.Crop.ShardAppliedLinksPart0366Block0007
import Cloud.Route.Crop.ShardAppliedLinksPart0366Block0008
import Cloud.Route.Crop.ShardAppliedLinksPart0366Block0009
import Cloud.Route.Crop.ShardAppliedLinksPart0366Block0010
import Cloud.Route.Crop.ShardAppliedLinksPart0366Block0011
import Cloud.Route.Crop.ShardAppliedLinksPart0366Block0012
import Cloud.Route.Crop.ShardAppliedLinksPart0366Block0013
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.SparsePart0366
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def changedRows : List CropIntegerSnapshot.Entry := ShardAppliedLinksPart0366Block0000.rows ++ (ShardAppliedLinksPart0366Block0001.rows ++ (ShardAppliedLinksPart0366Block0002.rows ++ (ShardAppliedLinksPart0366Block0003.rows ++ (ShardAppliedLinksPart0366Block0004.rows ++ (ShardAppliedLinksPart0366Block0005.rows ++ (ShardAppliedLinksPart0366Block0006.rows ++ (ShardAppliedLinksPart0366Block0007.rows ++ (ShardAppliedLinksPart0366Block0008.rows ++ (ShardAppliedLinksPart0366Block0009.rows ++ (ShardAppliedLinksPart0366Block0010.rows ++ (ShardAppliedLinksPart0366Block0011.rows ++ (ShardAppliedLinksPart0366Block0012.rows ++ (ShardAppliedLinksPart0366Block0013.rows ++ ([]))))))))))))))
def changed : Ledger := CropIntegerSnapshot.ledger changedRows
/-- Every actual source key resolves to the identical nine-dimensional source box. -/
theorem sourceCheck : SparseInteger.fastOverlaySubset SnapshotShard0366.sourceRows changedRows Target0366.rows = true := by native_decide

theorem changedCarries : SemanticRoute.Carries changed Target0366.ledger := by
  unfold changed changedRows
  apply SparseInteger.append_carries
  · exact ShardAppliedLinksPart0366Block0000.carries
  ·
    apply SparseInteger.append_carries
    · exact ShardAppliedLinksPart0366Block0001.carries
    ·
      apply SparseInteger.append_carries
      · exact ShardAppliedLinksPart0366Block0002.carries
      ·
        apply SparseInteger.append_carries
        · exact ShardAppliedLinksPart0366Block0003.carries
        ·
          apply SparseInteger.append_carries
          · exact ShardAppliedLinksPart0366Block0004.carries
          ·
            apply SparseInteger.append_carries
            · exact ShardAppliedLinksPart0366Block0005.carries
            ·
              apply SparseInteger.append_carries
              · exact ShardAppliedLinksPart0366Block0006.carries
              ·
                apply SparseInteger.append_carries
                · exact ShardAppliedLinksPart0366Block0007.carries
                ·
                  apply SparseInteger.append_carries
                  · exact ShardAppliedLinksPart0366Block0008.carries
                  ·
                    apply SparseInteger.append_carries
                    · exact ShardAppliedLinksPart0366Block0009.carries
                    ·
                      apply SparseInteger.append_carries
                      · exact ShardAppliedLinksPart0366Block0010.carries
                      ·
                        apply SparseInteger.append_carries
                        · exact ShardAppliedLinksPart0366Block0011.carries
                        ·
                          apply SparseInteger.append_carries
                          · exact ShardAppliedLinksPart0366Block0012.carries
                          ·
                            apply SparseInteger.append_carries
                            · exact ShardAppliedLinksPart0366Block0013.carries
                            ·
                              exact SparseInteger.empty_carries Target0366.ledger

/-- The entire numerical source shard routes to the same numerical target shard. -/
theorem carries : SemanticRoute.Carries SnapshotShard0366.source Target0366.ledger := by
  apply SparseInteger.sub_carries SnapshotShard0366.source changed Target0366.ledger
  · exact SparseInteger.checked_overlay_fast SnapshotShard0366.sourceRows changedRows Target0366.rows sourceCheck
  · exact changedCarries
end FifthStrict.CloudRoute.Crop.SparsePart0366
