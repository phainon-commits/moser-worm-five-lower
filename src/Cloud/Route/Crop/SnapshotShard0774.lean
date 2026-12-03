import Cloud.Route.SnapshotBridge
import Cloud.Route.Crop.Target0774
import Coverage.Historical.Snapshots.mixedView
import Coverage.Historical.Snapshots.stationaryView
open WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.SnapshotShard0774
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def sourceRows : List CropIntegerSnapshot.Entry := [((774,53,0,0),[(11790396253380733,14148475504056880),(339563412097365133,353711887601422013),(0,14148475504056880),(-24477271140341506,-21757574346970227),(-2690900777353873,-2152720621883098),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388)]),((774,53,1,0),[(11790396253380733,14148475504056880),(339563412097365133,353711887601422013),(0,14148475504056880),(-24477271140341506,-21757574346970227),(-2690900777353873,-2152720621883098),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388)]),((774,53,2,0),[(9432317002704587,14148475504056880),(339563412097365133,353711887601422013),(0,14148475504056880),(-24477271140341506,-21757574346970227),(-4305441243766195,-2152720621883098),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388)])]
def source : Ledger := CropIntegerSnapshot.ledger sourceRows
theorem sourceRows_eq : SnapshotBridge.decoded mixedView 774 = sourceRows := by native_decide
theorem targetRows_eq : SnapshotBridge.decoded stationaryView 774 = Target0774.rows := by native_decide
theorem source_lookup (k : Endpoint.Key) (h : k.1 = 774) : mixedView.lookup k = source k := by
  rw [SnapshotBridge.lookup_decoded, h, sourceRows_eq]
  rfl
theorem target_lookup (k : Endpoint.Key) (h : k.1 = 774) : stationaryView.lookup k = Target0774.ledger k := by
  rw [SnapshotBridge.lookup_decoded, h, targetRows_eq]
  rfl
end FifthStrict.CloudRoute.Crop.SnapshotShard0774
