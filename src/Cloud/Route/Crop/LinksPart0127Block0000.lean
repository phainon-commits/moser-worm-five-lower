import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0127Block0000
import Cloud.Route.Crop.Target0127
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0127Block0000
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((127,359,1,0),[(9432317002704587,18864634005409174),(70742377520284402,84890853024341283),(7074237752028440,14148475504056880),(0,2719696793371278),(12916323731298582,14821913466941381),(0,4742693930147745),(17221764975064777,19068114000921174),(0,2719696793371278),(0,4305441243766194)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0127.rows batchQueries = true := by native_decide
theorem linksP127L359S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P127L359S1O0.localLedger k = some b → Target0127.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P127L359S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0127Block0000
