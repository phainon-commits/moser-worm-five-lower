import Cloud.Route.SnapshotBridge
import Cloud.Route.Crop.Target0394
import Coverage.Historical.Snapshots.mixedView
import Coverage.Historical.Snapshots.stationaryView
open WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.SnapshotShard0394
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def sourceRows : List CropIntegerSnapshot.Entry := [((394,564,0,0),[(58362461454234633,58951981266903670),(141484755040568805,148558992792597245),(212227132560853208,219301370312881648),(-16318180760227671,-13598483966856393),(0,538180155470774),(-13598483966856393,-10878787173485114),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(4305441243766194,6458161865649291)]),((394,564,1,0),[(56593902016227524,58951981266903670),(141484755040568805,148558992792597245),(212227132560853208,219301370312881648),(-13598483966856393,-10878787173485114),(0,1076360310941548),(-13598483966856393,-10878787173485114),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(4305441243766194,8610882487532388)]),((394,564,2,0),[(56593902016227524,58951981266903670),(141484755040568805,148558992792597245),(219301370312881648,226375608064910089),(-16318180760227671,-13598483966856393),(0,1076360310941548),(-13598483966856393,-10878787173485114),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(4305441243766194,8610882487532388)])]
def source : Ledger := CropIntegerSnapshot.ledger sourceRows
theorem sourceRows_eq : SnapshotBridge.decoded mixedView 394 = sourceRows := by native_decide
theorem targetRows_eq : SnapshotBridge.decoded stationaryView 394 = Target0394.rows := by native_decide
theorem source_lookup (k : Endpoint.Key) (h : k.1 = 394) : mixedView.lookup k = source k := by
  rw [SnapshotBridge.lookup_decoded, h, sourceRows_eq]
  rfl
theorem target_lookup (k : Endpoint.Key) (h : k.1 = 394) : stationaryView.lookup k = Target0394.ledger k := by
  rw [SnapshotBridge.lookup_decoded, h, targetRows_eq]
  rfl
end FifthStrict.CloudRoute.Crop.SnapshotShard0394
