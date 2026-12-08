import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0318Block0001
import Cloud.Route.Crop.Target0318
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0318Block0001
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((318,839,5,0),[(4716158501352293,9432317002704587),(120262041784483484,123799160660497704),(0,7074237752028440),(-1359848396685640,0),(8610882487532388,11867024649797978),(1359848396685639,2719696793371278),(10763603109415485,12916323731298582),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388)]),((318,839,6,0),[(4716158501352293,9432317002704587),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-1359848396685640,0),(8610882487532388,11868124248682997),(1359848396685639,2719696793371278),(10763603109415485,12916323731298582),(0,2719696793371278),(4305441243766194,8610882487532388)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0318.rows batchQueries = true := by native_decide
theorem linksP318L839S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P318L839S5O0.localLedger k = some b → Target0318.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P318L839S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP318L839S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P318L839S6O0.localLedger k = some b → Target0318.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P318L839S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0318Block0001
