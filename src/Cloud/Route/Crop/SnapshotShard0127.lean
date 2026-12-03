import Cloud.Route.SnapshotBridge
import Cloud.Route.Crop.Target0127
import Coverage.Historical.Snapshots.mixedView
import Coverage.Historical.Snapshots.stationaryView
open WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.SnapshotShard0127
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def sourceRows : List CropIntegerSnapshot.Entry := [((127,359,0,0),[(9432317002704587,18864634005409174),(99039328528398163,113187804032455044),(7074237752028440,14148475504056880),(0,2719696793371278),(12916323731298582,13454503886769356),(0,5439393586742556),(12916323731298582,17221764975064777),(0,1359848396685639),(0,4305441243766194)]),((127,359,1,0),[(9432317002704587,18864634005409174),(70742377520284402,84890853024341283),(7074237752028440,14148475504056880),(0,2719696793371278),(12916323731298582,15069044353181679),(0,5439393586742556),(17221764975064777,25832647462597165),(0,2719696793371278),(0,4305441243766194)])]
def source : Ledger := CropIntegerSnapshot.ledger sourceRows
theorem sourceRows_eq : SnapshotBridge.decoded mixedView 127 = sourceRows := by native_decide
theorem targetRows_eq : SnapshotBridge.decoded stationaryView 127 = Target0127.rows := by native_decide
theorem source_lookup (k : Endpoint.Key) (h : k.1 = 127) : mixedView.lookup k = source k := by
  rw [SnapshotBridge.lookup_decoded, h, sourceRows_eq]
  rfl
theorem target_lookup (k : Endpoint.Key) (h : k.1 = 127) : stationaryView.lookup k = Target0127.ledger k := by
  rw [SnapshotBridge.lookup_decoded, h, targetRows_eq]
  rfl
end FifthStrict.CloudRoute.Crop.SnapshotShard0127
