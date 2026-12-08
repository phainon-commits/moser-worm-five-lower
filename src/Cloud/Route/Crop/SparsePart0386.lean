import Cloud.Route.SparseInteger
import Cloud.Route.Crop.SnapshotShard0386
import Cloud.Route.Crop.ShardAppliedLinksPart0386Block0000
import Cloud.Route.Crop.ShardAppliedLinksPart0386Block0001
import Cloud.Route.Crop.ShardAppliedLinksPart0386Block0002
import Cloud.Route.Crop.ShardAppliedLinksPart0386Block0003
import Cloud.Route.Crop.ShardAppliedLinksPart0386Block0004
import Cloud.Route.Crop.ShardAppliedLinksPart0386Block0005
import Cloud.Route.Crop.ShardAppliedLinksPart0386Block0006
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.SparsePart0386
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def changedRows : List CropIntegerSnapshot.Entry := ShardAppliedLinksPart0386Block0000.rows ++ (ShardAppliedLinksPart0386Block0001.rows ++ (ShardAppliedLinksPart0386Block0002.rows ++ (ShardAppliedLinksPart0386Block0003.rows ++ (ShardAppliedLinksPart0386Block0004.rows ++ (ShardAppliedLinksPart0386Block0005.rows ++ (ShardAppliedLinksPart0386Block0006.rows ++ ([])))))))
def changed : Ledger := CropIntegerSnapshot.ledger changedRows
/-- Every actual source key resolves to the identical nine-dimensional source box. -/
theorem sourceCheck : SparseInteger.fastOverlaySubset SnapshotShard0386.sourceRows changedRows Target0386.rows = true := by native_decide

theorem changedCarries : SemanticRoute.Carries changed Target0386.ledger := by
  unfold changed changedRows
  apply SparseInteger.append_carries
  · exact ShardAppliedLinksPart0386Block0000.carries
  ·
    apply SparseInteger.append_carries
    · exact ShardAppliedLinksPart0386Block0001.carries
    ·
      apply SparseInteger.append_carries
      · exact ShardAppliedLinksPart0386Block0002.carries
      ·
        apply SparseInteger.append_carries
        · exact ShardAppliedLinksPart0386Block0003.carries
        ·
          apply SparseInteger.append_carries
          · exact ShardAppliedLinksPart0386Block0004.carries
          ·
            apply SparseInteger.append_carries
            · exact ShardAppliedLinksPart0386Block0005.carries
            ·
              apply SparseInteger.append_carries
              · exact ShardAppliedLinksPart0386Block0006.carries
              ·
                exact SparseInteger.empty_carries Target0386.ledger

/-- The entire numerical source shard routes to the same numerical target shard. -/
theorem carries : SemanticRoute.Carries SnapshotShard0386.source Target0386.ledger := by
  apply SparseInteger.sub_carries SnapshotShard0386.source changed Target0386.ledger
  · exact SparseInteger.checked_overlay_fast SnapshotShard0386.sourceRows changedRows Target0386.rows sourceCheck
  · exact changedCarries
end FifthStrict.CloudRoute.Crop.SparsePart0386
