import Cloud.Route.SnapshotBridge
import Cloud.Route.Crop.Target0496
import Coverage.Historical.Snapshots.mixedView
import Coverage.Historical.Snapshots.stationaryView
open WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.SnapshotShard0496
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def sourceRows : List CropIntegerSnapshot.Entry := [((496,41,0,0),[(56593902016227524,75458536021636699),(113187804032455044,127336279536511924),(196310097618789216,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,0),(21757574346970226,32636361520455339),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-17221764975064777,-8610882487532389)]),((496,41,1,0),[(56593902016227524,75458536021636699),(127336279536511924,141484755040568805),(169781706048682566,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,0),(21757574346970226,32636361520455339),(-17221764975064777,-8610882487532389),(0,10878787173485113),(-17221764975064777,-8610882487532389)]),((496,41,2,0),[(56593902016227524,75458536021636699),(113187804032455044,127336279536511924),(169781706048682566,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,0),(21757574346970226,32636361520455339),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0)])]
def source : Ledger := CropIntegerSnapshot.ledger sourceRows
theorem sourceRows_eq : SnapshotBridge.decoded mixedView 496 = sourceRows := by native_decide
theorem targetRows_eq : SnapshotBridge.decoded stationaryView 496 = Target0496.rows := by native_decide
theorem source_lookup (k : Endpoint.Key) (h : k.1 = 496) : mixedView.lookup k = source k := by
  rw [SnapshotBridge.lookup_decoded, h, sourceRows_eq]
  rfl
theorem target_lookup (k : Endpoint.Key) (h : k.1 = 496) : stationaryView.lookup k = Target0496.ledger k := by
  rw [SnapshotBridge.lookup_decoded, h, targetRows_eq]
  rfl
end FifthStrict.CloudRoute.Crop.SnapshotShard0496
