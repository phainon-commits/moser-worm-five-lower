import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0926Block0001
import Cloud.Route.Crop.Target0926
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0926Block0001
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((926,449,1,0),[(0,4716158501352293),(339563412097365133,353711887601422013),(212227132560853208,215764251436867428),(-5439393586742557,0),(8610882487532388,12916323731298582),(-5439393586742557,0),(8610882487532388,12916323731298582),(0,5439393586742556),(8610882487532388,16122393792043157)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0926.rows batchQueries = true := by native_decide
theorem linksP926L449S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P926L449S1O0.localLedger k = some b → Target0926.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P926L449S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0926Block0001
