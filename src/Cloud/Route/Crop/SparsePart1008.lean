import Cloud.Route.SparseInteger
import Cloud.Route.Crop.SnapshotShard1008
import Cloud.Route.Crop.ShardAppliedLinksPart1008Block0000
import Cloud.Route.Crop.ShardAppliedLinksPart1008Block0001
import Cloud.Route.Crop.ShardAppliedLinksPart1008Block0002
open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.CloudRoute.Crop
namespace FifthStrict.CloudRoute.Crop.SparsePart1008
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def changedRows : List CropIntegerSnapshot.Entry := ShardAppliedLinksPart1008Block0000.rows ++ ShardAppliedLinksPart1008Block0001.rows ++ ShardAppliedLinksPart1008Block0002.rows ++ []
def changed : Ledger := CropIntegerSnapshot.ledger changedRows
/-- Every actual source key resolves to the identical nine-dimensional source box. -/
theorem sourceCheck : SnapshotShard1008.sourceRows.all
    (fun e => decide (FifthStrict.SparseRoute.overlay changed Target1008.ledger e.1 = some e.2)) = true := by decide +kernel

theorem changedCarries : SemanticRoute.Carries changed Target1008.ledger := by
  unfold changed changedRows
  apply SparseInteger.append_carries
  · exact ShardAppliedLinksPart1008Block0000.carries
  ·
    apply SparseInteger.append_carries
    · exact ShardAppliedLinksPart1008Block0001.carries
    ·
      apply SparseInteger.append_carries
      · exact ShardAppliedLinksPart1008Block0002.carries
      ·
        exact SparseInteger.empty_carries Target1008.ledger

/-- The entire numerical source shard routes to the same numerical target shard. -/
theorem carries : SemanticRoute.Carries SnapshotShard1008.source Target1008.ledger := by
  apply SparseInteger.sub_carries SnapshotShard1008.source changed Target1008.ledger
  · exact SparseInteger.checked_subset SnapshotShard1008.sourceRows _ sourceCheck
  · exact changedCarries
end FifthStrict.CloudRoute.Crop.SparsePart1008
