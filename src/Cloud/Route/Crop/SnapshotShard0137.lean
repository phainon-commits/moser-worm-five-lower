import Cloud.Route.SnapshotBridge
import Cloud.Route.Crop.Target0137
import Coverage.Historical.Snapshots.mixedView
import Coverage.Historical.Snapshots.stationaryView
open WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.SnapshotShard0137
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def sourceRows : List CropIntegerSnapshot.Entry := [((137,131,0,0),[(56593902016227524,75458536021636699),(0,14148475504056880),(194541538180782106,198078657056796327),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-10878787173485114,0),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0)]),((137,131,1,0),[(56593902016227524,75458536021636699),(0,28296951008113761),(169781706048682566,198078657056796327),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-10878787173485114,0),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0)])]
def source : Ledger := CropIntegerSnapshot.ledger sourceRows
theorem sourceRows_eq : SnapshotBridge.decoded mixedView 137 = sourceRows := by native_decide
theorem targetRows_eq : SnapshotBridge.decoded stationaryView 137 = Target0137.rows := by native_decide
theorem source_lookup (k : Endpoint.Key) (h : k.1 = 137) : mixedView.lookup k = source k := by
  rw [SnapshotBridge.lookup_decoded, h, sourceRows_eq]
  rfl
theorem target_lookup (k : Endpoint.Key) (h : k.1 = 137) : stationaryView.lookup k = Target0137.ledger k := by
  rw [SnapshotBridge.lookup_decoded, h, targetRows_eq]
  rfl
end FifthStrict.CloudRoute.Crop.SnapshotShard0137
