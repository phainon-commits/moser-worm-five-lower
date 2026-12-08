import Cloud.Route.SparseInteger
import Cloud.Route.Crop.SnapshotShard0894
import Cloud.Route.Crop.ShardAppliedLinksPart0894Block0000
import Cloud.Route.Crop.ShardAppliedLinksPart0894Block0001
import Cloud.Route.Crop.ShardAppliedLinksPart0894Block0002
import Cloud.Route.Crop.ShardAppliedLinksPart0894Block0003
import Cloud.Route.Crop.ShardAppliedLinksPart0894Block0004
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.SparsePart0894
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def changedRows : List CropIntegerSnapshot.Entry := ShardAppliedLinksPart0894Block0000.rows ++ (ShardAppliedLinksPart0894Block0001.rows ++ (ShardAppliedLinksPart0894Block0002.rows ++ (ShardAppliedLinksPart0894Block0003.rows ++ (ShardAppliedLinksPart0894Block0004.rows ++ ([])))))
def changed : Ledger := CropIntegerSnapshot.ledger changedRows
/-- Every actual source key resolves to the identical nine-dimensional source box. -/
theorem sourceCheck : SparseInteger.fastOverlaySubset SnapshotShard0894.sourceRows changedRows Target0894.rows = true := by native_decide

theorem changedCarries : SemanticRoute.Carries changed Target0894.ledger := by
  unfold changed changedRows
  apply SparseInteger.append_carries
  · exact ShardAppliedLinksPart0894Block0000.carries
  ·
    apply SparseInteger.append_carries
    · exact ShardAppliedLinksPart0894Block0001.carries
    ·
      apply SparseInteger.append_carries
      · exact ShardAppliedLinksPart0894Block0002.carries
      ·
        apply SparseInteger.append_carries
        · exact ShardAppliedLinksPart0894Block0003.carries
        ·
          apply SparseInteger.append_carries
          · exact ShardAppliedLinksPart0894Block0004.carries
          ·
            exact SparseInteger.empty_carries Target0894.ledger

/-- The entire numerical source shard routes to the same numerical target shard. -/
theorem carries : SemanticRoute.Carries SnapshotShard0894.source Target0894.ledger := by
  apply SparseInteger.sub_carries SnapshotShard0894.source changed Target0894.ledger
  · exact SparseInteger.checked_overlay_fast SnapshotShard0894.sourceRows changedRows Target0894.rows sourceCheck
  · exact changedCarries
end FifthStrict.CloudRoute.Crop.SparsePart0894
