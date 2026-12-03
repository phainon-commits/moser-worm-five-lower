import Cloud.Route.SnapshotBridge
import Cloud.Route.Crop.Target0994
import Coverage.Historical.Snapshots.mixedView
import Coverage.Historical.Snapshots.stationaryView
open WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.SnapshotShard0994
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def sourceRows : List CropIntegerSnapshot.Entry := [((994,70,0,0),[(56593902016227524,66026219018932111),(339563412097365133,353711887601422013),(221069929750888758,222838489188895868),(0,10878787173485113),(-7534522176590841,-6458161865649292),(0,10878787173485113),(-8610882487532389,0),(-5439393586742557,0),(0,1076360310941548)]),((994,70,1,0),[(56593902016227524,66026219018932111),(339563412097365133,353711887601422013),(219301370312881648,222838489188895868),(10878787173485113,21757574346970226),(-8610882487532389,-6458161865649292),(0,10878787173485113),(-8610882487532389,0),(-10878787173485114,0),(0,2152720621883097)])]
def source : Ledger := CropIntegerSnapshot.ledger sourceRows
theorem sourceRows_eq : SnapshotBridge.decoded mixedView 994 = sourceRows := by native_decide
theorem targetRows_eq : SnapshotBridge.decoded stationaryView 994 = Target0994.rows := by native_decide
theorem source_lookup (k : Endpoint.Key) (h : k.1 = 994) : mixedView.lookup k = source k := by
  rw [SnapshotBridge.lookup_decoded, h, sourceRows_eq]
  rfl
theorem target_lookup (k : Endpoint.Key) (h : k.1 = 994) : stationaryView.lookup k = Target0994.ledger k := by
  rw [SnapshotBridge.lookup_decoded, h, targetRows_eq]
  rfl
end FifthStrict.CloudRoute.Crop.SnapshotShard0994
