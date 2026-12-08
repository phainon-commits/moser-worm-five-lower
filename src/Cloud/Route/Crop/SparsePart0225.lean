import Cloud.Route.SparseInteger
import Cloud.Route.Crop.SnapshotShard0225
import Cloud.Route.Crop.ShardAppliedLinksPart0225Block0000
import Cloud.Route.Crop.ShardAppliedLinksPart0225Block0001
import Cloud.Route.Crop.ShardAppliedLinksPart0225Block0002
import Cloud.Route.Crop.ShardAppliedLinksPart0225Block0003
import Cloud.Route.Crop.ShardAppliedLinksPart0225Block0004
import Cloud.Route.Crop.ShardAppliedLinksPart0225Block0005
import Cloud.Route.Crop.ShardAppliedLinksPart0225Block0006
import Cloud.Route.Crop.ShardAppliedLinksPart0225Block0007
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.SparsePart0225
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def changedRows : List CropIntegerSnapshot.Entry := ShardAppliedLinksPart0225Block0000.rows ++ (ShardAppliedLinksPart0225Block0001.rows ++ (ShardAppliedLinksPart0225Block0002.rows ++ (ShardAppliedLinksPart0225Block0003.rows ++ (ShardAppliedLinksPart0225Block0004.rows ++ (ShardAppliedLinksPart0225Block0005.rows ++ (ShardAppliedLinksPart0225Block0006.rows ++ (ShardAppliedLinksPart0225Block0007.rows ++ ([]))))))))
def changed : Ledger := CropIntegerSnapshot.ledger changedRows
/-- Every actual source key resolves to the identical nine-dimensional source box. -/
theorem sourceCheck : SparseInteger.fastOverlaySubset SnapshotShard0225.sourceRows changedRows Target0225.rows = true := by native_decide

theorem changedCarries : SemanticRoute.Carries changed Target0225.ledger := by
  unfold changed changedRows
  apply SparseInteger.append_carries
  · exact ShardAppliedLinksPart0225Block0000.carries
  ·
    apply SparseInteger.append_carries
    · exact ShardAppliedLinksPart0225Block0001.carries
    ·
      apply SparseInteger.append_carries
      · exact ShardAppliedLinksPart0225Block0002.carries
      ·
        apply SparseInteger.append_carries
        · exact ShardAppliedLinksPart0225Block0003.carries
        ·
          apply SparseInteger.append_carries
          · exact ShardAppliedLinksPart0225Block0004.carries
          ·
            apply SparseInteger.append_carries
            · exact ShardAppliedLinksPart0225Block0005.carries
            ·
              apply SparseInteger.append_carries
              · exact ShardAppliedLinksPart0225Block0006.carries
              ·
                apply SparseInteger.append_carries
                · exact ShardAppliedLinksPart0225Block0007.carries
                ·
                  exact SparseInteger.empty_carries Target0225.ledger

/-- The entire numerical source shard routes to the same numerical target shard. -/
theorem carries : SemanticRoute.Carries SnapshotShard0225.source Target0225.ledger := by
  apply SparseInteger.sub_carries SnapshotShard0225.source changed Target0225.ledger
  · exact SparseInteger.checked_overlay_fast SnapshotShard0225.sourceRows changedRows Target0225.rows sourceCheck
  · exact changedCarries
end FifthStrict.CloudRoute.Crop.SparsePart0225
