import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0832Block0007
import Cloud.Route.Crop.Target0832
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0832Block0007
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((832,4713,2,0),[(66026219018932111,67205258644270184),(339563412097365133,343100530973379353),(0,7074237752028440),(2719696793371278,3059658892542687),(-3767261088295421,-3498171010560034),(-2719696793371279,0),(-6328238420719206,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0832.rows batchQueries = true := by native_decide
theorem linksP832L4713S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P832L4713S2O0.localLedger k = some b → Target0832.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P832L4713S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0832Block0007
