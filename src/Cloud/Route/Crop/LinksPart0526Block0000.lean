import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0526Block0000
import Cloud.Route.Crop.Target0526
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0526Block0000
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((526,43,0,0),[(14148475504056880,16506554754733027),(254672559073023850,268821034577080730),(0,14148475504056880),(-5022966265613908,0),(6458161865649291,8610882487532388),(-5439393586742557,-153321986866081),(8610882487532388,9687242798473936),(-5439393586742557,0),(0,8610882487532388)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0526.rows batchQueries = true := by native_decide
theorem linksP526L35S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P526L35S2O0.localLedger k = some b → Target0526.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P526L35S2O0.localLedger at h
  simp at h
theorem linksP526L43S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P526L43S0O0.localLedger k = some b → Target0526.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P526L43S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0526Block0000
