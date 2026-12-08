import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0590Block0001
import Cloud.Route.Crop.Target0590
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0590Block0001
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((590,112,3,0),[(9432317002704587,18864634005409174),(258209677949038070,261746796825052290),(14148475504056880,28296951008113761),(0,5439393586742556),(4305441243766194,6458161865649291),(-2719696793371279,-1359848396685640),(4761502403343524,8610882487532388),(-10878787173485114,-5439393586742557),(0,4305441243766194)]),((590,122,3,0),[(9432317002704587,14148475504056880),(261746796825052290,265283915701066510),(14148475504056880,28296951008113761),(0,5439393586742556),(4305441243766194,6458161865649291),(-2719696793371279,-1359848396685640),(5546483421273903,8610882487532388),(-10878787173485114,-5439393586742557),(0,4305441243766194)]),((590,150,0,0),[(9432317002704587,18864634005409174),(265283915701066510,268821034577080730),(7074237752028440,14148475504056880),(2471259142663101,5439393586742556),(4305441243766194,6149764730654185),(-679924198342820,0),(6458161865649291,6996342021120065),(-5439393586742557,0),(0,4305441243766194)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0590.rows batchQueries = true := by native_decide
theorem linksP590L112S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P590L112S3O0.localLedger k = some b → Target0590.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P590L112S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP590L122S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P590L122S3O0.localLedger k = some b → Target0590.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P590L122S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP590L150S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P590L150S0O0.localLedger k = some b → Target0590.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P590L150S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0590Block0001
