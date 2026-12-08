import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0850Block0000
import Cloud.Route.Crop.Target0850
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0850Block0000
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((850,176,1,0),[(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(0,2719696793371278),(-8610882487532389,-7534522176590841),(-2719696793371279,0),(-8610882487532389,-5809109572536118),(0,1359848396685639),(0,1076360310941548)]),((850,182,0,0),[(66026219018932111,68384298269608258),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(0,2719696793371278),(-8072702332061615,-7534522176590841),(-2719696793371279,0),(-8610882487532389,-5582793963485556),(1359848396685639,2719696793371278),(0,538180155470774)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0850.rows batchQueries = true := by native_decide
theorem linksP850L176S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P850L176S1O0.localLedger k = some b → Target0850.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P850L176S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP850L182S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P850L182S0O0.localLedger k = some b → Target0850.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P850L182S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0850Block0000
