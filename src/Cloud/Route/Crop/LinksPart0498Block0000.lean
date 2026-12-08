import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0498Block0000
import Cloud.Route.Crop.Target0498
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0498Block0000
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((498,158,0,0),[(56593902016227524,75458536021636699),(113187804032455044,127336279536511924),(221069929750888758,222838489188895868),(5439393586742556,10878787173485113),(-5381801554707744,-4305441243766195),(0,10878787173485113),(-8610882487532389,-279411967793350),(0,10878787173485113),(2152720621883097,3229080932824645)]),((498,158,1,0),[(56593902016227524,75458536021636699),(113187804032455044,127336279536511924),(221069929750888758,222838489188895868),(0,5439393586742556),(-5381801554707744,-4305441243766195),(0,10878787173485113),(-8610882487532389,-279412688369290),(0,10878787173485113),(2152720621883097,3229080932824645)]),((498,158,2,0),[(56593902016227524,75458536021636699),(127336279536511924,141484755040568805),(219301370312881648,222838489188895868),(0,10878787173485113),(-6458161865649292,-4305441243766195),(0,10878787173485113),(-8610882487532389,-516003710329661),(0,10878787173485113),(2152720621883097,4305441243766194)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0498.rows batchQueries = true := by native_decide
theorem linksP498L158S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P498L158S0O0.localLedger k = some b → Target0498.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P498L158S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP498L158S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P498L158S1O0.localLedger k = some b → Target0498.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P498L158S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP498L158S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P498L158S2O0.localLedger k = some b → Target0498.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P498L158S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0498Block0000
