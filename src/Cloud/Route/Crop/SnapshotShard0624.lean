import Cloud.Route.SnapshotBridge
import Cloud.Route.Crop.Target0624
import Coverage.Historical.Snapshots.mixedView
import Coverage.Historical.Snapshots.stationaryView
open WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.SnapshotShard0624
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def sourceRows : List CropIntegerSnapshot.Entry := [((624,116,0,0),[(73100456770960552,75458536021636699),(226375608064910089,228144167502917199),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,13598483966856391),(-12916323731298583,-8610882487532389),(5439393586742556,5779355685913965),(-4305441243766195,0)])]
def source : Ledger := CropIntegerSnapshot.ledger sourceRows
theorem sourceRows_eq : SnapshotBridge.decoded mixedView 624 = sourceRows := by native_decide
theorem targetRows_eq : SnapshotBridge.decoded stationaryView 624 = Target0624.rows := by native_decide
theorem source_lookup (k : Endpoint.Key) (h : k.1 = 624) : mixedView.lookup k = source k := by
  rw [SnapshotBridge.lookup_decoded, h, sourceRows_eq]
  rfl
theorem target_lookup (k : Endpoint.Key) (h : k.1 = 624) : stationaryView.lookup k = Target0624.ledger k := by
  rw [SnapshotBridge.lookup_decoded, h, targetRows_eq]
  rfl
end FifthStrict.CloudRoute.Crop.SnapshotShard0624
