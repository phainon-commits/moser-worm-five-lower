import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0083Block0000
import Cloud.Route.Crop.Target0083
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0083Block0000
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((83,125,11,0),[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(0,14148475504056880),(5439393586742556,10878787173485113),(-3197232917411763,0),(-5439393586742557,0),(-4305441243766195,-2152720621883098),(5439393586742556,10878787173485113),(0,4305441243766194)]),((83,194,0,0),[(57772941641565597,58951981266903670),(84890853024341283,91965090776369723),(0,7074237752028440),(5439393586742556,8159090380113834),(-4843621399236970,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(0,3693337202571910)]),((83,194,1,0),[(57772941641565597,58951981266903670),(84890853024341283,91965090776369723),(0,7074237752028440),(5439393586742556,8159090380113834),(-4843621399236970,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-4485954163742488),(0,2719696793371278),(0,4051655838716493)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0083.rows batchQueries = true := by native_decide
theorem linksP83L125S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P83L125S11O0.localLedger k = some b → Target0083.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P83L125S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP83L194S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P83L194S0O0.localLedger k = some b → Target0083.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P83L194S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP83L194S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P83L194S1O0.localLedger k = some b → Target0083.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P83L194S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0083Block0000
