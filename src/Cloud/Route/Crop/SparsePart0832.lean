import Cloud.Route.SparseInteger
import Cloud.Route.Crop.SnapshotShard0832
import Cloud.Route.Crop.ShardAppliedLinksPart0832Block0000
import Cloud.Route.Crop.ShardAppliedLinksPart0832Block0001
import Cloud.Route.Crop.ShardAppliedLinksPart0832Block0002
import Cloud.Route.Crop.ShardAppliedLinksPart0832Block0003
import Cloud.Route.Crop.ShardAppliedLinksPart0832Block0004
import Cloud.Route.Crop.ShardAppliedLinksPart0832Block0005
import Cloud.Route.Crop.ShardAppliedLinksPart0832Block0006
import Cloud.Route.Crop.ShardAppliedLinksPart0832Block0007
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.SparsePart0832
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def changedRows : List CropIntegerSnapshot.Entry := ShardAppliedLinksPart0832Block0000.rows ++ ShardAppliedLinksPart0832Block0001.rows ++ ShardAppliedLinksPart0832Block0002.rows ++ ShardAppliedLinksPart0832Block0003.rows ++ ShardAppliedLinksPart0832Block0004.rows ++ ShardAppliedLinksPart0832Block0005.rows ++ ShardAppliedLinksPart0832Block0006.rows ++ ShardAppliedLinksPart0832Block0007.rows ++ []
def changed : Ledger := CropIntegerSnapshot.ledger changedRows
/-- Every actual source key resolves to the identical nine-dimensional source box. -/
theorem sourceCheck : SnapshotShard0832.sourceRows.all
    (fun e => decide (FifthStrict.SparseRoute.overlay changed Target0832.ledger e.1 = some e.2)) = true := by decide +kernel

theorem changedCarries : SemanticRoute.Carries changed Target0832.ledger := by
  unfold changed changedRows
  apply SparseInteger.append_carries
  · exact ShardAppliedLinksPart0832Block0000.carries
  ·
    apply SparseInteger.append_carries
    · exact ShardAppliedLinksPart0832Block0001.carries
    ·
      apply SparseInteger.append_carries
      · exact ShardAppliedLinksPart0832Block0002.carries
      ·
        apply SparseInteger.append_carries
        · exact ShardAppliedLinksPart0832Block0003.carries
        ·
          apply SparseInteger.append_carries
          · exact ShardAppliedLinksPart0832Block0004.carries
          ·
            apply SparseInteger.append_carries
            · exact ShardAppliedLinksPart0832Block0005.carries
            ·
              apply SparseInteger.append_carries
              · exact ShardAppliedLinksPart0832Block0006.carries
              ·
                apply SparseInteger.append_carries
                · exact ShardAppliedLinksPart0832Block0007.carries
                ·
                  exact SparseInteger.empty_carries Target0832.ledger

/-- The entire numerical source shard routes to the same numerical target shard. -/
theorem carries : SemanticRoute.Carries SnapshotShard0832.source Target0832.ledger := by
  apply SparseInteger.sub_carries SnapshotShard0832.source changed Target0832.ledger
  · exact SparseInteger.checked_subset SnapshotShard0832.sourceRows _ sourceCheck
  · exact changedCarries
end FifthStrict.CloudRoute.Crop.SparsePart0832
