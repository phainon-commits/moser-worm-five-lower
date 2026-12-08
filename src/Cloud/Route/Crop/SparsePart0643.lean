import Cloud.Route.SparseInteger
import Cloud.Route.Crop.SnapshotShard0643
import Cloud.Route.Crop.ShardAppliedLinksPart0643Block0000
import Cloud.Route.Crop.ShardAppliedLinksPart0643Block0001
import Cloud.Route.Crop.ShardAppliedLinksPart0643Block0002
import Cloud.Route.Crop.ShardAppliedLinksPart0643Block0003
import Cloud.Route.Crop.ShardAppliedLinksPart0643Block0004
import Cloud.Route.Crop.ShardAppliedLinksPart0643Block0005
import Cloud.Route.Crop.ShardAppliedLinksPart0643Block0006
import Cloud.Route.Crop.ShardAppliedLinksPart0643Block0007
import Cloud.Route.Crop.ShardAppliedLinksPart0643Block0008
import Cloud.Route.Crop.ShardAppliedLinksPart0643Block0009
import Cloud.Route.Crop.ShardAppliedLinksPart0643Block0010
import Cloud.Route.Crop.ShardAppliedLinksPart0643Block0011
import Cloud.Route.Crop.ShardAppliedLinksPart0643Block0012
import Cloud.Route.Crop.ShardAppliedLinksPart0643Block0013
import Cloud.Route.Crop.ShardAppliedLinksPart0643Block0014
import Cloud.Route.Crop.ShardAppliedLinksPart0643Block0015
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.SparsePart0643
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def changedRows : List CropIntegerSnapshot.Entry := ShardAppliedLinksPart0643Block0000.rows ++ (ShardAppliedLinksPart0643Block0001.rows ++ (ShardAppliedLinksPart0643Block0002.rows ++ (ShardAppliedLinksPart0643Block0003.rows ++ (ShardAppliedLinksPart0643Block0004.rows ++ (ShardAppliedLinksPart0643Block0005.rows ++ (ShardAppliedLinksPart0643Block0006.rows ++ (ShardAppliedLinksPart0643Block0007.rows ++ (ShardAppliedLinksPart0643Block0008.rows ++ (ShardAppliedLinksPart0643Block0009.rows ++ (ShardAppliedLinksPart0643Block0010.rows ++ (ShardAppliedLinksPart0643Block0011.rows ++ (ShardAppliedLinksPart0643Block0012.rows ++ (ShardAppliedLinksPart0643Block0013.rows ++ (ShardAppliedLinksPart0643Block0014.rows ++ (ShardAppliedLinksPart0643Block0015.rows ++ ([]))))))))))))))))
def changed : Ledger := CropIntegerSnapshot.ledger changedRows
/-- Every actual source key resolves to the identical nine-dimensional source box. -/
theorem sourceCheck : SparseInteger.fastOverlaySubset SnapshotShard0643.sourceRows changedRows Target0643.rows = true := by native_decide

theorem changedCarries : SemanticRoute.Carries changed Target0643.ledger := by
  unfold changed changedRows
  apply SparseInteger.append_carries
  · exact ShardAppliedLinksPart0643Block0000.carries
  ·
    apply SparseInteger.append_carries
    · exact ShardAppliedLinksPart0643Block0001.carries
    ·
      apply SparseInteger.append_carries
      · exact ShardAppliedLinksPart0643Block0002.carries
      ·
        apply SparseInteger.append_carries
        · exact ShardAppliedLinksPart0643Block0003.carries
        ·
          apply SparseInteger.append_carries
          · exact ShardAppliedLinksPart0643Block0004.carries
          ·
            apply SparseInteger.append_carries
            · exact ShardAppliedLinksPart0643Block0005.carries
            ·
              apply SparseInteger.append_carries
              · exact ShardAppliedLinksPart0643Block0006.carries
              ·
                apply SparseInteger.append_carries
                · exact ShardAppliedLinksPart0643Block0007.carries
                ·
                  apply SparseInteger.append_carries
                  · exact ShardAppliedLinksPart0643Block0008.carries
                  ·
                    apply SparseInteger.append_carries
                    · exact ShardAppliedLinksPart0643Block0009.carries
                    ·
                      apply SparseInteger.append_carries
                      · exact ShardAppliedLinksPart0643Block0010.carries
                      ·
                        apply SparseInteger.append_carries
                        · exact ShardAppliedLinksPart0643Block0011.carries
                        ·
                          apply SparseInteger.append_carries
                          · exact ShardAppliedLinksPart0643Block0012.carries
                          ·
                            apply SparseInteger.append_carries
                            · exact ShardAppliedLinksPart0643Block0013.carries
                            ·
                              apply SparseInteger.append_carries
                              · exact ShardAppliedLinksPart0643Block0014.carries
                              ·
                                apply SparseInteger.append_carries
                                · exact ShardAppliedLinksPart0643Block0015.carries
                                ·
                                  exact SparseInteger.empty_carries Target0643.ledger

/-- The entire numerical source shard routes to the same numerical target shard. -/
theorem carries : SemanticRoute.Carries SnapshotShard0643.source Target0643.ledger := by
  apply SparseInteger.sub_carries SnapshotShard0643.source changed Target0643.ledger
  · exact SparseInteger.checked_overlay_fast SnapshotShard0643.sourceRows changedRows Target0643.rows sourceCheck
  · exact changedCarries
end FifthStrict.CloudRoute.Crop.SparsePart0643
