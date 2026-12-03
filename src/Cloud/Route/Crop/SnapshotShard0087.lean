import Cloud.Route.SnapshotBridge
import Cloud.Route.Crop.Target0087
import Coverage.Historical.Snapshots.mixedView
import Coverage.Historical.Snapshots.stationaryView
open WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.SnapshotShard0087
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def sourceRows : List CropIntegerSnapshot.Entry := [((87,17,0,0),[(56593902016227524,75458536021636699),(99039328528398163,106113566280426603),(0,28296951008113761),(0,10878787173485113),(-1076360310941549,0),(-10878787173485114,0),(0,2152720621883097),(0,10878787173485113),(0,17221764975064777)]),((87,17,1,0),[(56593902016227524,75458536021636699),(99039328528398163,106113566280426603),(0,28296951008113761),(10878787173485113,21757574346970226),(-4305441243766195,0),(-10878787173485114,0),(0,4305441243766194),(0,21757574346970226),(0,17221764975064777)])]
def source : Ledger := CropIntegerSnapshot.ledger sourceRows
theorem sourceRows_eq : SnapshotBridge.decoded mixedView 87 = sourceRows := by native_decide
theorem targetRows_eq : SnapshotBridge.decoded stationaryView 87 = Target0087.rows := by native_decide
theorem source_lookup (k : Endpoint.Key) (h : k.1 = 87) : mixedView.lookup k = source k := by
  rw [SnapshotBridge.lookup_decoded, h, sourceRows_eq]
  rfl
theorem target_lookup (k : Endpoint.Key) (h : k.1 = 87) : stationaryView.lookup k = Target0087.ledger k := by
  rw [SnapshotBridge.lookup_decoded, h, targetRows_eq]
  rfl
end FifthStrict.CloudRoute.Crop.SnapshotShard0087
