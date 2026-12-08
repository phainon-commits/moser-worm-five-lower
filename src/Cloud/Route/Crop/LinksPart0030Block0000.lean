import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0030Block0000
import Cloud.Route.Crop.Target0030
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0030Block0000
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((30,112,2,0),[(0,18864634005409174),(14148475504056880,28296951008113761),(14148475504056880,28296951008113761),(-10878787173485114,-5439393586742557),(0,7434871568067969),(-10878787173485114,0),(0,8610882487532388),(0,10878787173485113),(0,8610882487532388)]),((30,112,3,0),[(0,18864634005409174),(14148475504056880,28296951008113761),(14148475504056880,28296951008113761),(-5439393586742557,0),(0,7948260308309994),(-10878787173485114,0),(0,8610882487532388),(0,10878787173485113),(0,8610882487532388)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0030.rows batchQueries = true := by native_decide
theorem linksP30L112S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P30L112S2O0.localLedger k = some b → Target0030.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P30L112S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP30L112S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P30L112S3O0.localLedger k = some b → Target0030.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P30L112S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0030Block0000
