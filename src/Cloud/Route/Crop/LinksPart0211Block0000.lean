import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0211Block0000
import Cloud.Route.Crop.Target0211
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0211Block0000
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((211,180,4,0),[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(5439393586742556,10878787173485113),(-4265947197049947,0),(-10878787173485114,-5439393586742557),(-4305441243766195,-2152720621883098),(0,5439393586742556),(4305441243766194,8610882487532388)]),((211,268,0,0),[(56593902016227524,75458536021636699),(84890853024341283,99039328528398163),(221069929750888758,222838489188895868),(5439393586742556,10878787173485113),(-5381801554707744,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-1319146124261360),(0,10878787173485113),(2152720621883097,3229080932824645)]),((211,268,1,0),[(56593902016227524,75458536021636699),(84890853024341283,99039328528398163),(221069929750888758,222838489188895868),(0,5439393586742556),(-5381801554707744,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-1319146844837300),(0,10878787173485113),(2152720621883097,3229080932824645)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0211.rows batchQueries = true := by native_decide
theorem linksP211L180S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P211L180S4O0.localLedger k = some b → Target0211.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P211L180S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP211L268S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P211L268S0O0.localLedger k = some b → Target0211.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P211L268S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP211L268S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P211L268S1O0.localLedger k = some b → Target0211.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P211L268S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0211Block0000
