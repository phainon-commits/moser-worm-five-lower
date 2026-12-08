import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0097Block0001
import Cloud.Route.Crop.Target0097
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0097Block0001
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((97,220,1,0),[(66026219018932111,75458536021636699),(84890853024341283,86659412462348393),(0,14148475504056880),(12238635570170752,13598483966856391),(-9687242798473938,-8610882487532389),(0,5439393586742556),(-15911245585961638,-12916323731298583),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]),((97,220,3,0),[(66026219018932111,75458536021636699),(84890853024341283,88427971900355503),(0,14148475504056880),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(5439393586742556,10878787173485113),(-16504637711136153,-8610882487532389),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]),((97,442,0,0),[(57772941641565597,58951981266903670),(84890853024341283,91965090776369723),(0,7074237752028440),(10878787173485113,16318180760227669),(-5919981710178518,-5381801554707744),(0,5439393586742556),(-12696161840778860,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0097.rows batchQueries = true := by native_decide
theorem linksP97L220S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P97L220S1O0.localLedger k = some b → Target0097.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P97L220S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP97L220S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P97L220S3O0.localLedger k = some b → Target0097.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P97L220S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP97L442S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P97L442S0O0.localLedger k = some b → Target0097.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P97L442S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP97L442S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P97L442S2O0.localLedger k = some b → Target0097.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P97L442S2O0.localLedger at h
  simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0097Block0001
