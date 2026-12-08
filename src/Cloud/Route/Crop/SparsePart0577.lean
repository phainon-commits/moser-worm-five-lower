import Cloud.Route.SparseInteger
import Cloud.Route.Crop.SnapshotShard0577
import Cloud.Route.Crop.ShardAppliedLinksPart0577Block0000
import Cloud.Route.Crop.ShardAppliedLinksPart0577Block0001
import Cloud.Route.Crop.ShardAppliedLinksPart0577Block0002
import Cloud.Route.Crop.ShardAppliedLinksPart0577Block0003
import Cloud.Route.Crop.ShardAppliedLinksPart0577Block0004
import Cloud.Route.Crop.ShardAppliedLinksPart0577Block0005
import Cloud.Route.Crop.ShardAppliedLinksPart0577Block0006
import Cloud.Route.Crop.ShardAppliedLinksPart0577Block0007
import Cloud.Route.Crop.ShardAppliedLinksPart0577Block0008
import Cloud.Route.Crop.ShardAppliedLinksPart0577Block0009
import Cloud.Route.Crop.ShardAppliedLinksPart0577Block0010
import Cloud.Route.Crop.ShardAppliedLinksPart0577Block0011
import Cloud.Route.Crop.ShardAppliedLinksPart0577Block0012
import Cloud.Route.Crop.ShardAppliedLinksPart0577Block0013
import Cloud.Route.Crop.ShardAppliedLinksPart0577Block0014
import Cloud.Route.Crop.ShardAppliedLinksPart0577Block0015
import Cloud.Route.Crop.ShardAppliedLinksPart0577Block0016
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.SparsePart0577
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def changedRows : List CropIntegerSnapshot.Entry := ShardAppliedLinksPart0577Block0000.rows ++ (ShardAppliedLinksPart0577Block0001.rows ++ (ShardAppliedLinksPart0577Block0002.rows ++ (ShardAppliedLinksPart0577Block0003.rows ++ (ShardAppliedLinksPart0577Block0004.rows ++ (ShardAppliedLinksPart0577Block0005.rows ++ (ShardAppliedLinksPart0577Block0006.rows ++ (ShardAppliedLinksPart0577Block0007.rows ++ (ShardAppliedLinksPart0577Block0008.rows ++ (ShardAppliedLinksPart0577Block0009.rows ++ (ShardAppliedLinksPart0577Block0010.rows ++ (ShardAppliedLinksPart0577Block0011.rows ++ (ShardAppliedLinksPart0577Block0012.rows ++ (ShardAppliedLinksPart0577Block0013.rows ++ (ShardAppliedLinksPart0577Block0014.rows ++ (ShardAppliedLinksPart0577Block0015.rows ++ (ShardAppliedLinksPart0577Block0016.rows ++ ([])))))))))))))))))
def changed : Ledger := CropIntegerSnapshot.ledger changedRows
/-- Every actual source key resolves to the identical nine-dimensional source box. -/
theorem sourceCheck : SparseInteger.fastOverlaySubset SnapshotShard0577.sourceRows changedRows Target0577.rows = true := by native_decide

theorem changedCarries : SemanticRoute.Carries changed Target0577.ledger := by
  unfold changed changedRows
  apply SparseInteger.append_carries
  · exact ShardAppliedLinksPart0577Block0000.carries
  ·
    apply SparseInteger.append_carries
    · exact ShardAppliedLinksPart0577Block0001.carries
    ·
      apply SparseInteger.append_carries
      · exact ShardAppliedLinksPart0577Block0002.carries
      ·
        apply SparseInteger.append_carries
        · exact ShardAppliedLinksPart0577Block0003.carries
        ·
          apply SparseInteger.append_carries
          · exact ShardAppliedLinksPart0577Block0004.carries
          ·
            apply SparseInteger.append_carries
            · exact ShardAppliedLinksPart0577Block0005.carries
            ·
              apply SparseInteger.append_carries
              · exact ShardAppliedLinksPart0577Block0006.carries
              ·
                apply SparseInteger.append_carries
                · exact ShardAppliedLinksPart0577Block0007.carries
                ·
                  apply SparseInteger.append_carries
                  · exact ShardAppliedLinksPart0577Block0008.carries
                  ·
                    apply SparseInteger.append_carries
                    · exact ShardAppliedLinksPart0577Block0009.carries
                    ·
                      apply SparseInteger.append_carries
                      · exact ShardAppliedLinksPart0577Block0010.carries
                      ·
                        apply SparseInteger.append_carries
                        · exact ShardAppliedLinksPart0577Block0011.carries
                        ·
                          apply SparseInteger.append_carries
                          · exact ShardAppliedLinksPart0577Block0012.carries
                          ·
                            apply SparseInteger.append_carries
                            · exact ShardAppliedLinksPart0577Block0013.carries
                            ·
                              apply SparseInteger.append_carries
                              · exact ShardAppliedLinksPart0577Block0014.carries
                              ·
                                apply SparseInteger.append_carries
                                · exact ShardAppliedLinksPart0577Block0015.carries
                                ·
                                  apply SparseInteger.append_carries
                                  · exact ShardAppliedLinksPart0577Block0016.carries
                                  ·
                                    exact SparseInteger.empty_carries Target0577.ledger

/-- The entire numerical source shard routes to the same numerical target shard. -/
theorem carries : SemanticRoute.Carries SnapshotShard0577.source Target0577.ledger := by
  apply SparseInteger.sub_carries SnapshotShard0577.source changed Target0577.ledger
  · exact SparseInteger.checked_overlay_fast SnapshotShard0577.sourceRows changedRows Target0577.rows sourceCheck
  · exact changedCarries
end FifthStrict.CloudRoute.Crop.SparsePart0577
