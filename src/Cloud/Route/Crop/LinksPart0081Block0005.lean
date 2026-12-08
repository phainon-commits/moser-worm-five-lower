import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0081Block0005
import Cloud.Route.Crop.Target0081
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0081Block0005
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((81,272,7,0),[(56593902016227524,66026219018932111),(84890853024341283,91965090776369723),(7074237752028440,14148475504056880),(13598483966856391,14958332363542030),(-8490681773765841,-6458161865649292),(-1359848396685640,0),(-8610882487532389,-6659449710562660),(2719696793371278,5439393586742556),(-2152720621883098,0)]),((81,272,8,0),[(56593902016227524,66026219018932111),(84890853024341283,91965090776369723),(7074237752028440,14148475504056880),(13598483966856391,14958332363542030),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-8610882487532389,-4551017847703094),(2719696793371278,5439393586742556),(-2152720621883098,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0081.rows batchQueries = true := by native_decide
theorem linksP81L272S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P81L272S7O0.localLedger k = some b → Target0081.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P81L272S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP81L272S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P81L272S8O0.localLedger k = some b → Target0081.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P81L272S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0081Block0005
