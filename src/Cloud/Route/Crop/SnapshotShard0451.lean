import Cloud.Route.SnapshotBridge
import Cloud.Route.Crop.Target0451
import Coverage.Historical.Snapshots.mixedView
import Coverage.Historical.Snapshots.stationaryView
open WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.Crop.SnapshotShard0451
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def sourceRows : List CropIntegerSnapshot.Entry := [((451,28,0,0),[(56593902016227524,61310060517579817),(212227132560853208,226375608064910089),(221069929750888758,222838489188895868),(0,5439393586742556),(-6996342021120067,-6458161865649292),(-5439393586742557,0),(-8610882487532389,0),(-5439393586742557,0),(0,1076360310941548)]),((451,103,0,0),[(56593902016227524,75458536021636699),(198078657056796327,212227132560853208),(221069929750888758,222838489188895868),(0,10878787173485113),(-5381801554707744,-4305441243766195),(-5439393586742557,0),(-8610882487532389,0),(-5439393586742557,0),(2152720621883097,3229080932824645)]),((451,103,1,0),[(56593902016227524,75458536021636699),(212227132560853208,226375608064910089),(219301370312881648,222838489188895868),(0,10878787173485113),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-10878787173485114,0),(2152720621883097,4305441243766194)]),((451,103,2,0),[(56593902016227524,75458536021636699),(212227132560853208,226375608064910089),(219301370312881648,222838489188895868),(0,10878787173485113),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-8610882487532389,0),(-10878787173485114,0),(2152720621883097,4305441243766194)])]
def source : Ledger := CropIntegerSnapshot.ledger sourceRows
theorem sourceRows_eq : SnapshotBridge.decoded mixedView 451 = sourceRows := by native_decide
theorem targetRows_eq : SnapshotBridge.decoded stationaryView 451 = Target0451.rows := by native_decide
theorem source_lookup (k : Endpoint.Key) (h : k.1 = 451) : mixedView.lookup k = source k := by
  rw [SnapshotBridge.lookup_decoded, h, sourceRows_eq]
  rfl
theorem target_lookup (k : Endpoint.Key) (h : k.1 = 451) : stationaryView.lookup k = Target0451.ledger k := by
  rw [SnapshotBridge.lookup_decoded, h, targetRows_eq]
  rfl
end FifthStrict.CloudRoute.Crop.SnapshotShard0451
