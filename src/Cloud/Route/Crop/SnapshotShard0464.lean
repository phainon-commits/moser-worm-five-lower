import Cloud.Route.SnapshotBridge
import Cloud.Route.Crop.Target0464
import Coverage.Historical.Snapshots.mixedView
import Coverage.Historical.Snapshots.stationaryView
open WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.SnapshotShard0464
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def sourceRows : List CropIntegerSnapshot.Entry := [((464,5,0,0),[(0,18864634005409174),(113187804032455044,141484755040568805),(194541538180782106,198078657056796327),(0,10878787173485113),(-17221764975064777,0),(-10878787173485114,0),(-17221764975064777,0),(10878787173485113,21757574346970226),(-12916323731298583,-8610882487532389)]),((464,5,1,0),[(0,18864634005409174),(113187804032455044,141484755040568805),(194541538180782106,198078657056796327),(0,10878787173485113),(-17221764975064777,0),(-10878787173485114,0),(-17221764975064777,0),(0,10878787173485113),(-17221764975064777,-12916323731298583)]),((464,5,2,0),[(0,18864634005409174),(113187804032455044,141484755040568805),(191004419304767886,198078657056796327),(10878787173485113,21757574346970226),(-17221764975064777,0),(-10878787173485114,0),(-17221764975064777,0),(0,21757574346970226),(-17221764975064777,0)])]
def source : Ledger := CropIntegerSnapshot.ledger sourceRows
theorem sourceRows_eq : SnapshotBridge.decoded mixedView 464 = sourceRows := by native_decide
theorem targetRows_eq : SnapshotBridge.decoded stationaryView 464 = Target0464.rows := by native_decide
theorem source_lookup (k : Endpoint.Key) (h : k.1 = 464) : mixedView.lookup k = source k := by
  rw [SnapshotBridge.lookup_decoded, h, sourceRows_eq]
  rfl
theorem target_lookup (k : Endpoint.Key) (h : k.1 = 464) : stationaryView.lookup k = Target0464.ledger k := by
  rw [SnapshotBridge.lookup_decoded, h, targetRows_eq]
  rfl
end FifthStrict.CloudRoute.Crop.SnapshotShard0464
