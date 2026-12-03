import Cloud.Route.SnapshotBridge
import Cloud.Route.Crop.Target0336
import Coverage.Historical.Snapshots.mixedView
import Coverage.Historical.Snapshots.stationaryView
open WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.SnapshotShard0336
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def sourceRows : List CropIntegerSnapshot.Entry := [((336,247,0,0),[(56593902016227524,61310060517579817),(113187804032455044,127336279536511924),(0,14148475504056880),(0,1359848396685639),(-2152720621883098,-1076360310941549),(-10878787173485114,0),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0)]),((336,247,1,0),[(56593902016227524,61310060517579817),(127336279536511924,141484755040568805),(0,28296951008113761),(0,5439393586742556),(-2152720621883098,0),(-10878787173485114,0),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0)]),((336,247,2,0),[(56593902016227524,61310060517579817),(155633230544625685,169781706048682566),(0,28296951008113761),(0,5439393586742556),(-2152720621883098,0),(-10878787173485114,0),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0)])]
def source : Ledger := CropIntegerSnapshot.ledger sourceRows
theorem sourceRows_eq : SnapshotBridge.decoded mixedView 336 = sourceRows := by native_decide
theorem targetRows_eq : SnapshotBridge.decoded stationaryView 336 = Target0336.rows := by native_decide
theorem source_lookup (k : Endpoint.Key) (h : k.1 = 336) : mixedView.lookup k = source k := by
  rw [SnapshotBridge.lookup_decoded, h, sourceRows_eq]
  rfl
theorem target_lookup (k : Endpoint.Key) (h : k.1 = 336) : stationaryView.lookup k = Target0336.ledger k := by
  rw [SnapshotBridge.lookup_decoded, h, targetRows_eq]
  rfl
end FifthStrict.CloudRoute.Crop.SnapshotShard0336
