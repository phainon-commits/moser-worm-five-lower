import Cloud.Route.SparseInteger
import Cloud.Route.Crop.SnapshotShard0268
import Cloud.Route.Crop.ShardAppliedLinksPart0268Block0000
import Cloud.Route.Crop.ShardAppliedLinksPart0268Block0001
import Cloud.Route.Crop.ShardAppliedLinksPart0268Block0002
import Cloud.Route.Crop.ShardAppliedLinksPart0268Block0003
import Cloud.Route.Crop.ShardAppliedLinksPart0268Block0004
import Cloud.Route.Crop.ShardAppliedLinksPart0268Block0005
import Cloud.Route.Crop.ShardAppliedLinksPart0268Block0006
import Cloud.Route.Crop.ShardAppliedLinksPart0268Block0007
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.SparsePart0268
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def changedRows : List CropIntegerSnapshot.Entry := ShardAppliedLinksPart0268Block0000.rows ++ (ShardAppliedLinksPart0268Block0001.rows ++ (ShardAppliedLinksPart0268Block0002.rows ++ (ShardAppliedLinksPart0268Block0003.rows ++ (ShardAppliedLinksPart0268Block0004.rows ++ (ShardAppliedLinksPart0268Block0005.rows ++ (ShardAppliedLinksPart0268Block0006.rows ++ (ShardAppliedLinksPart0268Block0007.rows ++ ([]))))))))
def changed : Ledger := CropIntegerSnapshot.ledger changedRows
/-- Every actual source key resolves to the identical nine-dimensional source box. -/
theorem sourceCheck : SparseInteger.fastOverlaySubset SnapshotShard0268.sourceRows changedRows Target0268.rows = true := by native_decide

theorem changedCarries : SemanticRoute.Carries changed Target0268.ledger := by
  unfold changed changedRows
  apply SparseInteger.append_carries
  · exact ShardAppliedLinksPart0268Block0000.carries
  ·
    apply SparseInteger.append_carries
    · exact ShardAppliedLinksPart0268Block0001.carries
    ·
      apply SparseInteger.append_carries
      · exact ShardAppliedLinksPart0268Block0002.carries
      ·
        apply SparseInteger.append_carries
        · exact ShardAppliedLinksPart0268Block0003.carries
        ·
          apply SparseInteger.append_carries
          · exact ShardAppliedLinksPart0268Block0004.carries
          ·
            apply SparseInteger.append_carries
            · exact ShardAppliedLinksPart0268Block0005.carries
            ·
              apply SparseInteger.append_carries
              · exact ShardAppliedLinksPart0268Block0006.carries
              ·
                apply SparseInteger.append_carries
                · exact ShardAppliedLinksPart0268Block0007.carries
                ·
                  exact SparseInteger.empty_carries Target0268.ledger

/-- The entire numerical source shard routes to the same numerical target shard. -/
theorem carries : SemanticRoute.Carries SnapshotShard0268.source Target0268.ledger := by
  apply SparseInteger.sub_carries SnapshotShard0268.source changed Target0268.ledger
  · exact SparseInteger.checked_overlay_fast SnapshotShard0268.sourceRows changedRows Target0268.rows sourceCheck
  · exact changedCarries
end FifthStrict.CloudRoute.Crop.SparsePart0268
