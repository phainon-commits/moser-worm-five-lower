import Cloud.Route.SnapshotBridge
import Cloud.Route.Crop.Target0237
import Coverage.Historical.Snapshots.mixedView
import Coverage.Historical.Snapshots.stationaryView
open WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.SnapshotShard0237
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def sourceRows : List CropIntegerSnapshot.Entry := [((237,130,0,0),[(0,18864634005409174),(81353734148327062,84890853024341283),(219301370312881648,226375608064910089),(5439393586742556,10878787173485113),(0,8610882487532388),(0,10878787173485113),(10763603109415485,12916323731298582),(-5439393586742557,0),(-2152720621883098,0)]),((237,130,1,0),[(0,18864634005409174),(81353734148327062,84890853024341283),(219301370312881648,226375608064910089),(0,5439393586742556),(0,8610882487532388),(0,10878787173485113),(10763603109415485,12916323731298582),(-5439393586742557,0),(-2152720621883098,0)]),((237,130,2,0),[(0,18864634005409174),(81353734148327062,84890853024341283),(212227132560853208,226375608064910089),(10878787173485113,21757574346970226),(0,8610882487532388),(0,10878787173485113),(10763603109415485,12916323731298582),(-5439393586742557,0),(-8610882487532389,0)])]
def source : Ledger := CropIntegerSnapshot.ledger sourceRows
theorem sourceRows_eq : SnapshotBridge.decoded mixedView 237 = sourceRows := by native_decide
theorem targetRows_eq : SnapshotBridge.decoded stationaryView 237 = Target0237.rows := by native_decide
theorem source_lookup (k : Endpoint.Key) (h : k.1 = 237) : mixedView.lookup k = source k := by
  rw [SnapshotBridge.lookup_decoded, h, sourceRows_eq]
  rfl
theorem target_lookup (k : Endpoint.Key) (h : k.1 = 237) : stationaryView.lookup k = Target0237.ledger k := by
  rw [SnapshotBridge.lookup_decoded, h, targetRows_eq]
  rfl
end FifthStrict.CloudRoute.Crop.SnapshotShard0237
