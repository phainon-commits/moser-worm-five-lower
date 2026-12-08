import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0606Block0000
import Cloud.Route.Crop.Target0606
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0606Block0000
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((606,123,3,0),[(16506554754733027,18864634005409174),(254672559073023850,261746796825052290),(0,7074237752028440),(0,5439393586742556),(0,4305441243766194),(-10878787173485114,-5439393586742557),(4305441243766194,8592068249729086),(0,2719696793371278),(0,4305441243766194)]),((606,123,4,0),[(16506554754733027,18864634005409174),(254672559073023850,261746796825052290),(7074237752028440,14148475504056880),(0,5439393586742556),(0,4305441243766194),(-10878787173485114,-5439393586742557),(4305441243766194,7910649126525957),(0,2719696793371278),(0,4305441243766194)]),((606,123,6,0),[(16506554754733027,18864634005409174),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(0,5439393586742556),(0,4305441243766194),(-10878787173485114,-5439393586742557),(4305441243766194,7266580336616448),(0,2719696793371278),(0,4305441243766194)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0606.rows batchQueries = true := by native_decide
theorem linksP606L123S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P606L123S3O0.localLedger k = some b → Target0606.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P606L123S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP606L123S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P606L123S4O0.localLedger k = some b → Target0606.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P606L123S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP606L123S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P606L123S6O0.localLedger k = some b → Target0606.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P606L123S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0606Block0000
