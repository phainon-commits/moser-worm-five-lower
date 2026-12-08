import Cloud.Route.SparseInteger
import Cloud.Route.Crop.SnapshotShard0369
import Cloud.Route.Crop.ShardAppliedLinksPart0369Block0000
import Cloud.Route.Crop.ShardAppliedLinksPart0369Block0001
import Cloud.Route.Crop.ShardAppliedLinksPart0369Block0002
import Cloud.Route.Crop.ShardAppliedLinksPart0369Block0003
import Cloud.Route.Crop.ShardAppliedLinksPart0369Block0004
import Cloud.Route.Crop.ShardAppliedLinksPart0369Block0005
import Cloud.Route.Crop.ShardAppliedLinksPart0369Block0006
import Cloud.Route.Crop.ShardAppliedLinksPart0369Block0007
import Cloud.Route.Crop.ShardAppliedLinksPart0369Block0008
import Cloud.Route.Crop.ShardAppliedLinksPart0369Block0009
import Cloud.Route.Crop.ShardAppliedLinksPart0369Block0010
import Cloud.Route.Crop.ShardAppliedLinksPart0369Block0011
import Cloud.Route.Crop.ShardAppliedLinksPart0369Block0012
import Cloud.Route.Crop.ShardAppliedLinksPart0369Block0013
import Cloud.Route.Crop.ShardAppliedLinksPart0369Block0014
import Cloud.Route.Crop.ShardAppliedLinksPart0369Block0015
import Cloud.Route.Crop.ShardAppliedLinksPart0369Block0016
import Cloud.Route.Crop.ShardAppliedLinksPart0369Block0017
import Cloud.Route.Crop.ShardAppliedLinksPart0369Block0018
import Cloud.Route.Crop.ShardAppliedLinksPart0369Block0019
import Cloud.Route.Crop.ShardAppliedLinksPart0369Block0020
import Cloud.Route.Crop.ShardAppliedLinksPart0369Block0021
import Cloud.Route.Crop.ShardAppliedLinksPart0369Block0022
import Cloud.Route.Crop.ShardAppliedLinksPart0369Block0023
import Cloud.Route.Crop.ShardAppliedLinksPart0369Block0024
import Cloud.Route.Crop.ShardAppliedLinksPart0369Block0025
import Cloud.Route.Crop.ShardAppliedLinksPart0369Block0026
import Cloud.Route.Crop.ShardAppliedLinksPart0369Block0027
import Cloud.Route.Crop.ShardAppliedLinksPart0369Block0028
import Cloud.Route.Crop.ShardAppliedLinksPart0369Block0029
import Cloud.Route.Crop.ShardAppliedLinksPart0369Block0030
import Cloud.Route.Crop.ShardAppliedLinksPart0369Block0031
import Cloud.Route.Crop.ShardAppliedLinksPart0369Block0032
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.SparsePart0369
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def changedRows : List CropIntegerSnapshot.Entry := ShardAppliedLinksPart0369Block0000.rows ++ (ShardAppliedLinksPart0369Block0001.rows ++ (ShardAppliedLinksPart0369Block0002.rows ++ (ShardAppliedLinksPart0369Block0003.rows ++ (ShardAppliedLinksPart0369Block0004.rows ++ (ShardAppliedLinksPart0369Block0005.rows ++ (ShardAppliedLinksPart0369Block0006.rows ++ (ShardAppliedLinksPart0369Block0007.rows ++ (ShardAppliedLinksPart0369Block0008.rows ++ (ShardAppliedLinksPart0369Block0009.rows ++ (ShardAppliedLinksPart0369Block0010.rows ++ (ShardAppliedLinksPart0369Block0011.rows ++ (ShardAppliedLinksPart0369Block0012.rows ++ (ShardAppliedLinksPart0369Block0013.rows ++ (ShardAppliedLinksPart0369Block0014.rows ++ (ShardAppliedLinksPart0369Block0015.rows ++ (ShardAppliedLinksPart0369Block0016.rows ++ (ShardAppliedLinksPart0369Block0017.rows ++ (ShardAppliedLinksPart0369Block0018.rows ++ (ShardAppliedLinksPart0369Block0019.rows ++ (ShardAppliedLinksPart0369Block0020.rows ++ (ShardAppliedLinksPart0369Block0021.rows ++ (ShardAppliedLinksPart0369Block0022.rows ++ (ShardAppliedLinksPart0369Block0023.rows ++ (ShardAppliedLinksPart0369Block0024.rows ++ (ShardAppliedLinksPart0369Block0025.rows ++ (ShardAppliedLinksPart0369Block0026.rows ++ (ShardAppliedLinksPart0369Block0027.rows ++ (ShardAppliedLinksPart0369Block0028.rows ++ (ShardAppliedLinksPart0369Block0029.rows ++ (ShardAppliedLinksPart0369Block0030.rows ++ (ShardAppliedLinksPart0369Block0031.rows ++ (ShardAppliedLinksPart0369Block0032.rows ++ ([])))))))))))))))))))))))))))))))))
def changed : Ledger := CropIntegerSnapshot.ledger changedRows
/-- Every actual source key resolves to the identical nine-dimensional source box. -/
theorem sourceCheck : SparseInteger.fastOverlaySubset SnapshotShard0369.sourceRows changedRows Target0369.rows = true := by native_decide

theorem changedCarries : SemanticRoute.Carries changed Target0369.ledger := by
  unfold changed changedRows
  apply SparseInteger.append_carries
  · exact ShardAppliedLinksPart0369Block0000.carries
  ·
    apply SparseInteger.append_carries
    · exact ShardAppliedLinksPart0369Block0001.carries
    ·
      apply SparseInteger.append_carries
      · exact ShardAppliedLinksPart0369Block0002.carries
      ·
        apply SparseInteger.append_carries
        · exact ShardAppliedLinksPart0369Block0003.carries
        ·
          apply SparseInteger.append_carries
          · exact ShardAppliedLinksPart0369Block0004.carries
          ·
            apply SparseInteger.append_carries
            · exact ShardAppliedLinksPart0369Block0005.carries
            ·
              apply SparseInteger.append_carries
              · exact ShardAppliedLinksPart0369Block0006.carries
              ·
                apply SparseInteger.append_carries
                · exact ShardAppliedLinksPart0369Block0007.carries
                ·
                  apply SparseInteger.append_carries
                  · exact ShardAppliedLinksPart0369Block0008.carries
                  ·
                    apply SparseInteger.append_carries
                    · exact ShardAppliedLinksPart0369Block0009.carries
                    ·
                      apply SparseInteger.append_carries
                      · exact ShardAppliedLinksPart0369Block0010.carries
                      ·
                        apply SparseInteger.append_carries
                        · exact ShardAppliedLinksPart0369Block0011.carries
                        ·
                          apply SparseInteger.append_carries
                          · exact ShardAppliedLinksPart0369Block0012.carries
                          ·
                            apply SparseInteger.append_carries
                            · exact ShardAppliedLinksPart0369Block0013.carries
                            ·
                              apply SparseInteger.append_carries
                              · exact ShardAppliedLinksPart0369Block0014.carries
                              ·
                                apply SparseInteger.append_carries
                                · exact ShardAppliedLinksPart0369Block0015.carries
                                ·
                                  apply SparseInteger.append_carries
                                  · exact ShardAppliedLinksPart0369Block0016.carries
                                  ·
                                    apply SparseInteger.append_carries
                                    · exact ShardAppliedLinksPart0369Block0017.carries
                                    ·
                                      apply SparseInteger.append_carries
                                      · exact ShardAppliedLinksPart0369Block0018.carries
                                      ·
                                        apply SparseInteger.append_carries
                                        · exact ShardAppliedLinksPart0369Block0019.carries
                                        ·
                                          apply SparseInteger.append_carries
                                          · exact ShardAppliedLinksPart0369Block0020.carries
                                          ·
                                            apply SparseInteger.append_carries
                                            · exact ShardAppliedLinksPart0369Block0021.carries
                                            ·
                                              apply SparseInteger.append_carries
                                              · exact ShardAppliedLinksPart0369Block0022.carries
                                              ·
                                                apply SparseInteger.append_carries
                                                · exact ShardAppliedLinksPart0369Block0023.carries
                                                ·
                                                  apply SparseInteger.append_carries
                                                  · exact ShardAppliedLinksPart0369Block0024.carries
                                                  ·
                                                    apply SparseInteger.append_carries
                                                    · exact ShardAppliedLinksPart0369Block0025.carries
                                                    ·
                                                      apply SparseInteger.append_carries
                                                      · exact ShardAppliedLinksPart0369Block0026.carries
                                                      ·
                                                        apply SparseInteger.append_carries
                                                        · exact ShardAppliedLinksPart0369Block0027.carries
                                                        ·
                                                          apply SparseInteger.append_carries
                                                          · exact ShardAppliedLinksPart0369Block0028.carries
                                                          ·
                                                            apply SparseInteger.append_carries
                                                            · exact ShardAppliedLinksPart0369Block0029.carries
                                                            ·
                                                              apply SparseInteger.append_carries
                                                              · exact ShardAppliedLinksPart0369Block0030.carries
                                                              ·
                                                                apply SparseInteger.append_carries
                                                                · exact ShardAppliedLinksPart0369Block0031.carries
                                                                ·
                                                                  apply SparseInteger.append_carries
                                                                  · exact ShardAppliedLinksPart0369Block0032.carries
                                                                  ·
                                                                    exact SparseInteger.empty_carries Target0369.ledger

/-- The entire numerical source shard routes to the same numerical target shard. -/
theorem carries : SemanticRoute.Carries SnapshotShard0369.source Target0369.ledger := by
  apply SparseInteger.sub_carries SnapshotShard0369.source changed Target0369.ledger
  · exact SparseInteger.checked_overlay_fast SnapshotShard0369.sourceRows changedRows Target0369.rows sourceCheck
  · exact changedCarries
end FifthStrict.CloudRoute.Crop.SparsePart0369
