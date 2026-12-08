import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0260Block0001
import Cloud.Route.Crop.Target0260
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0260Block0001
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((260,333,3,0),[(14148475504056880,18864634005409174),(137947636164554584,141484755040568805),(21222713256085320,28296951008113761),(-10878787173485114,-8159090380113836),(-1076360310941549,0),(-10878787173485114,-9518938776799475),(0,2152720621883097),(-2719696793371279,0),(-8289140286121458,-4305441243766195)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0260.rows batchQueries = true := by native_decide
theorem linksP260L333S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P260L333S3O0.localLedger k = some b → Target0260.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P260L333S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0260Block0001
