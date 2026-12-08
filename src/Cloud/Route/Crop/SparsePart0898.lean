import Cloud.Route.SparseInteger
import Cloud.Route.Crop.SnapshotShard0898
import Cloud.Route.Crop.ShardAppliedLinksPart0898Block0000
import Cloud.Route.Crop.ShardAppliedLinksPart0898Block0001
import Cloud.Route.Crop.ShardAppliedLinksPart0898Block0002
import Cloud.Route.Crop.ShardAppliedLinksPart0898Block0003
import Cloud.Route.Crop.ShardAppliedLinksPart0898Block0004
import Cloud.Route.Crop.ShardAppliedLinksPart0898Block0005
import Cloud.Route.Crop.ShardAppliedLinksPart0898Block0006
import Cloud.Route.Crop.ShardAppliedLinksPart0898Block0007
import Cloud.Route.Crop.ShardAppliedLinksPart0898Block0008
import Cloud.Route.Crop.ShardAppliedLinksPart0898Block0009
import Cloud.Route.Crop.ShardAppliedLinksPart0898Block0010
import Cloud.Route.Crop.ShardAppliedLinksPart0898Block0011
import Cloud.Route.Crop.ShardAppliedLinksPart0898Block0012
import Cloud.Route.Crop.ShardAppliedLinksPart0898Block0013
import Cloud.Route.Crop.ShardAppliedLinksPart0898Block0014
import Cloud.Route.Crop.ShardAppliedLinksPart0898Block0015
import Cloud.Route.Crop.ShardAppliedLinksPart0898Block0016
import Cloud.Route.Crop.ShardAppliedLinksPart0898Block0017
import Cloud.Route.Crop.ShardAppliedLinksPart0898Block0018
import Cloud.Route.Crop.ShardAppliedLinksPart0898Block0019
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.SparsePart0898
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def changedRows : List CropIntegerSnapshot.Entry := ShardAppliedLinksPart0898Block0000.rows ++ (ShardAppliedLinksPart0898Block0001.rows ++ (ShardAppliedLinksPart0898Block0002.rows ++ (ShardAppliedLinksPart0898Block0003.rows ++ (ShardAppliedLinksPart0898Block0004.rows ++ (ShardAppliedLinksPart0898Block0005.rows ++ (ShardAppliedLinksPart0898Block0006.rows ++ (ShardAppliedLinksPart0898Block0007.rows ++ (ShardAppliedLinksPart0898Block0008.rows ++ (ShardAppliedLinksPart0898Block0009.rows ++ (ShardAppliedLinksPart0898Block0010.rows ++ (ShardAppliedLinksPart0898Block0011.rows ++ (ShardAppliedLinksPart0898Block0012.rows ++ (ShardAppliedLinksPart0898Block0013.rows ++ (ShardAppliedLinksPart0898Block0014.rows ++ (ShardAppliedLinksPart0898Block0015.rows ++ (ShardAppliedLinksPart0898Block0016.rows ++ (ShardAppliedLinksPart0898Block0017.rows ++ (ShardAppliedLinksPart0898Block0018.rows ++ (ShardAppliedLinksPart0898Block0019.rows ++ ([]))))))))))))))))))))
def changed : Ledger := CropIntegerSnapshot.ledger changedRows
/-- Every actual source key resolves to the identical nine-dimensional source box. -/
theorem sourceCheck : SparseInteger.fastOverlaySubset SnapshotShard0898.sourceRows changedRows Target0898.rows = true := by native_decide

theorem changedCarries : SemanticRoute.Carries changed Target0898.ledger := by
  unfold changed changedRows
  apply SparseInteger.append_carries
  · exact ShardAppliedLinksPart0898Block0000.carries
  ·
    apply SparseInteger.append_carries
    · exact ShardAppliedLinksPart0898Block0001.carries
    ·
      apply SparseInteger.append_carries
      · exact ShardAppliedLinksPart0898Block0002.carries
      ·
        apply SparseInteger.append_carries
        · exact ShardAppliedLinksPart0898Block0003.carries
        ·
          apply SparseInteger.append_carries
          · exact ShardAppliedLinksPart0898Block0004.carries
          ·
            apply SparseInteger.append_carries
            · exact ShardAppliedLinksPart0898Block0005.carries
            ·
              apply SparseInteger.append_carries
              · exact ShardAppliedLinksPart0898Block0006.carries
              ·
                apply SparseInteger.append_carries
                · exact ShardAppliedLinksPart0898Block0007.carries
                ·
                  apply SparseInteger.append_carries
                  · exact ShardAppliedLinksPart0898Block0008.carries
                  ·
                    apply SparseInteger.append_carries
                    · exact ShardAppliedLinksPart0898Block0009.carries
                    ·
                      apply SparseInteger.append_carries
                      · exact ShardAppliedLinksPart0898Block0010.carries
                      ·
                        apply SparseInteger.append_carries
                        · exact ShardAppliedLinksPart0898Block0011.carries
                        ·
                          apply SparseInteger.append_carries
                          · exact ShardAppliedLinksPart0898Block0012.carries
                          ·
                            apply SparseInteger.append_carries
                            · exact ShardAppliedLinksPart0898Block0013.carries
                            ·
                              apply SparseInteger.append_carries
                              · exact ShardAppliedLinksPart0898Block0014.carries
                              ·
                                apply SparseInteger.append_carries
                                · exact ShardAppliedLinksPart0898Block0015.carries
                                ·
                                  apply SparseInteger.append_carries
                                  · exact ShardAppliedLinksPart0898Block0016.carries
                                  ·
                                    apply SparseInteger.append_carries
                                    · exact ShardAppliedLinksPart0898Block0017.carries
                                    ·
                                      apply SparseInteger.append_carries
                                      · exact ShardAppliedLinksPart0898Block0018.carries
                                      ·
                                        apply SparseInteger.append_carries
                                        · exact ShardAppliedLinksPart0898Block0019.carries
                                        ·
                                          exact SparseInteger.empty_carries Target0898.ledger

/-- The entire numerical source shard routes to the same numerical target shard. -/
theorem carries : SemanticRoute.Carries SnapshotShard0898.source Target0898.ledger := by
  apply SparseInteger.sub_carries SnapshotShard0898.source changed Target0898.ledger
  · exact SparseInteger.checked_overlay_fast SnapshotShard0898.sourceRows changedRows Target0898.rows sourceCheck
  · exact changedCarries
end FifthStrict.CloudRoute.Crop.SparsePart0898
