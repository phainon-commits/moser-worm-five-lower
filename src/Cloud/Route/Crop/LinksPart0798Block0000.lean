import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0798Block0000
import Cloud.Route.Crop.Target0798
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0798Block0000
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((798,39,0,0),[(0,9432317002704587),(339563412097365133,343100530973379353),(0,14148475504056880),(-21757574346970227,-16318180760227671),(4305441243766194,5381801554707742),(-21757574346970227,-16318180760227671),(7534522176590839,8610882487532388),(0,10878787173485113),(0,5930558323831405)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0798.rows batchQueries = true := by native_decide
theorem linksP798L7S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P798L7S0O0.localLedger k = some b → Target0798.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P798L7S0O0.localLedger at h
  simp at h
theorem linksP798L7S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P798L7S1O0.localLedger k = some b → Target0798.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P798L7S1O0.localLedger at h
  simp at h
theorem linksP798L39S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P798L39S0O0.localLedger k = some b → Target0798.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P798L39S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0798Block0000
