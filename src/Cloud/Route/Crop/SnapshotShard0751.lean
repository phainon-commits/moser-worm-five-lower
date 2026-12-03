import Cloud.Route.SnapshotBridge
import Cloud.Route.Crop.Target0751
import Coverage.Historical.Snapshots.mixedView
import Coverage.Historical.Snapshots.stationaryView
open WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.SnapshotShard0751
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def sourceRows : List CropIntegerSnapshot.Entry := [((751,252,0,0),[(0,18864634005409174),(330720614907329582,332489174345336692),(212227132560853208,226375608064910089),(10878787173485113,21757574346970226),(8610882487532388,9687242798473936),(0,10878787173485113),(7534522176590839,8610882487532388),(-5439393586742557,0),(0,8610882487532388)])]
def source : Ledger := CropIntegerSnapshot.ledger sourceRows
theorem sourceRows_eq : SnapshotBridge.decoded mixedView 751 = sourceRows := by native_decide
theorem targetRows_eq : SnapshotBridge.decoded stationaryView 751 = Target0751.rows := by native_decide
theorem source_lookup (k : Endpoint.Key) (h : k.1 = 751) : mixedView.lookup k = source k := by
  rw [SnapshotBridge.lookup_decoded, h, sourceRows_eq]
  rfl
theorem target_lookup (k : Endpoint.Key) (h : k.1 = 751) : stationaryView.lookup k = Target0751.ledger k := by
  rw [SnapshotBridge.lookup_decoded, h, targetRows_eq]
  rfl
end FifthStrict.CloudRoute.Crop.SnapshotShard0751
