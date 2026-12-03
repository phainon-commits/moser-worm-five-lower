import Cloud.Route.SnapshotBridge
import Cloud.Route.Crop.Target0928
import Coverage.Historical.Snapshots.mixedView
import Coverage.Historical.Snapshots.stationaryView
open WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.SnapshotShard0928
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def sourceRows : List CropIntegerSnapshot.Entry := [((928,93,0,0),[(56593902016227524,75458536021636699),(367860363105478894,396157314113592655),(196310097618789216,198078657056796327),(-10878787173485114,0),(-8610882487532389,0),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-12916323731298583,-8610882487532389)]),((928,93,1,0),[(56593902016227524,75458536021636699),(367860363105478894,396157314113592655),(191004419304767886,198078657056796327),(-10878787173485114,0),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0),(-10878787173485114,0),(-17221764975064777,0)]),((928,93,2,0),[(56593902016227524,75458536021636699),(367860363105478894,396157314113592655),(191004419304767886,198078657056796327),(-10878787173485114,0),(-8610882487532389,0),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-17221764975064777,0)])]
def source : Ledger := CropIntegerSnapshot.ledger sourceRows
theorem sourceRows_eq : SnapshotBridge.decoded mixedView 928 = sourceRows := by native_decide
theorem targetRows_eq : SnapshotBridge.decoded stationaryView 928 = Target0928.rows := by native_decide
theorem source_lookup (k : Endpoint.Key) (h : k.1 = 928) : mixedView.lookup k = source k := by
  rw [SnapshotBridge.lookup_decoded, h, sourceRows_eq]
  rfl
theorem target_lookup (k : Endpoint.Key) (h : k.1 = 928) : stationaryView.lookup k = Target0928.ledger k := by
  rw [SnapshotBridge.lookup_decoded, h, targetRows_eq]
  rfl
end FifthStrict.CloudRoute.Crop.SnapshotShard0928
