import Cloud.Route.SnapshotBridge
import Cloud.Route.Crop.Target0908
import Coverage.Historical.Snapshots.mixedView
import Coverage.Historical.Snapshots.stationaryView
open WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.SnapshotShard0908
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def sourceRows : List CropIntegerSnapshot.Entry := [((908,40,0,0),[(0,4716158501352293),(382008838609535774,396157314113592655),(198078657056796327,226375608064910089),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-23117422743655867,-21757574346970227),(4305441243766194,8610882487532388),(-10878787173485114,0),(-17221764975064777,0)])]
def source : Ledger := CropIntegerSnapshot.ledger sourceRows
theorem sourceRows_eq : SnapshotBridge.decoded mixedView 908 = sourceRows := by native_decide
theorem targetRows_eq : SnapshotBridge.decoded stationaryView 908 = Target0908.rows := by native_decide
theorem source_lookup (k : Endpoint.Key) (h : k.1 = 908) : mixedView.lookup k = source k := by
  rw [SnapshotBridge.lookup_decoded, h, sourceRows_eq]
  rfl
theorem target_lookup (k : Endpoint.Key) (h : k.1 = 908) : stationaryView.lookup k = Target0908.ledger k := by
  rw [SnapshotBridge.lookup_decoded, h, targetRows_eq]
  rfl
end FifthStrict.CloudRoute.Crop.SnapshotShard0908
