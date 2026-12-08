import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0016Block0001
import Cloud.Route.Crop.Target0016
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0016Block0001
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((16,1113,4,0),[(70742377520284405,75458536021636699),(28296951008113761,42445426512170641),(14148475504056880,17685594380071100),(-21757574346970227,-19037877553598949),(-8610882487532389,-4939756317746729),(-16318180760227671,-10878787173485114),(-13755291019258118,-12916323731298583),(1359848396685639,2719696793371278),(-4305441243766195,-841645668729925)]),((16,1113,6,0),[(70742377520284405,75458536021636699),(28296951008113761,42445426512170641),(14148475504056880,17685594380071100),(-21757574346970227,-19037877553598949),(-6529709291921431,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,-5971882633436215),(1359848396685639,2719696793371278),(-4305441243766195,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0016.rows batchQueries = true := by native_decide
theorem linksP16L1113S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P16L1113S4O0.localLedger k = some b → Target0016.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P16L1113S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP16L1113S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P16L1113S6O0.localLedger k = some b → Target0016.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P16L1113S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0016Block0001
