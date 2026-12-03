import Cloud.Route.SnapshotBridge
import Cloud.Route.Crop.Target0278
import Coverage.Historical.Snapshots.mixedView
import Coverage.Historical.Snapshots.stationaryView
open WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.SnapshotShard0278
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def sourceRows : List CropIntegerSnapshot.Entry := [((278,104,0,0),[(11790396253380733,14148475504056880),(141484755040568805,155633230544625685),(0,14148475504056880),(-13598483966856393,-12918559768513574),(-538180155470775,0),(-16318180760227671,-10878787173485114),(0,4305441243766194),(0,5439393586742556),(0,8610882487532388)]),((278,104,1,0),[(11790396253380733,14148475504056880),(141484755040568805,155633230544625685),(0,14148475504056880),(-13598483966856393,-12238635570170754),(-1076360310941549,0),(-21757574346970227,-16318180760227671),(0,8610882487532388),(0,10878787173485113),(0,8610882487532388)])]
def source : Ledger := CropIntegerSnapshot.ledger sourceRows
theorem sourceRows_eq : SnapshotBridge.decoded mixedView 278 = sourceRows := by native_decide
theorem targetRows_eq : SnapshotBridge.decoded stationaryView 278 = Target0278.rows := by native_decide
theorem source_lookup (k : Endpoint.Key) (h : k.1 = 278) : mixedView.lookup k = source k := by
  rw [SnapshotBridge.lookup_decoded, h, sourceRows_eq]
  rfl
theorem target_lookup (k : Endpoint.Key) (h : k.1 = 278) : stationaryView.lookup k = Target0278.ledger k := by
  rw [SnapshotBridge.lookup_decoded, h, targetRows_eq]
  rfl
end FifthStrict.CloudRoute.Crop.SnapshotShard0278
