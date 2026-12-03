import Cloud.Route.SnapshotBridge
import Cloud.Route.Crop.Target0563
import Coverage.Historical.Snapshots.mixedView
import Coverage.Historical.Snapshots.stationaryView
open WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.SnapshotShard0563
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def sourceRows : List CropIntegerSnapshot.Entry := [((563,266,0,0),[(63668139768255964,66026219018932111),(318340698841279812,325414936593308252),(0,14148475504056880),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-12916323731298583,-8610882487532389),(2719696793371278,3399620991714097),(0,4305441243766194)]),((563,266,1,0),[(61310060517579817,66026219018932111),(325414936593308252,339563412097365133),(0,14148475504056880),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(0,4305441243766194)])]
def source : Ledger := CropIntegerSnapshot.ledger sourceRows
theorem sourceRows_eq : SnapshotBridge.decoded mixedView 563 = sourceRows := by native_decide
theorem targetRows_eq : SnapshotBridge.decoded stationaryView 563 = Target0563.rows := by native_decide
theorem source_lookup (k : Endpoint.Key) (h : k.1 = 563) : mixedView.lookup k = source k := by
  rw [SnapshotBridge.lookup_decoded, h, sourceRows_eq]
  rfl
theorem target_lookup (k : Endpoint.Key) (h : k.1 = 563) : stationaryView.lookup k = Target0563.ledger k := by
  rw [SnapshotBridge.lookup_decoded, h, targetRows_eq]
  rfl
end FifthStrict.CloudRoute.Crop.SnapshotShard0563
