import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0278Block0000
import Cloud.Route.Crop.Target0278
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0278Block0000
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((278,104,0,0),[(11790396253380733,14148475504056880),(141484755040568805,155633230544625685),(0,14148475504056880),(-13598483966856393,-12918559768513574),(-538180155470775,0),(-16318180760227671,-10878787173485114),(334056844232012,4305441243766194),(0,5439393586742556),(0,3861523950512076)]),((278,104,1,0),[(11790396253380733,14148475504056880),(141484755040568805,155633230544625685),(0,14148475504056880),(-13598483966856393,-12238635570170754),(-1076360310941549,0),(-21757574346970227,-16318180760227671),(0,5820808843504117),(0,10878787173485113),(0,4729256630011552)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0278.rows batchQueries = true := by native_decide
theorem linksP278L104S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P278L104S0O0.localLedger k = some b → Target0278.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P278L104S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP278L104S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P278L104S1O0.localLedger k = some b → Target0278.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P278L104S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0278Block0000
