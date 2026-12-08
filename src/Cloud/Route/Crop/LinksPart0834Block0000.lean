import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0834Block0000
import Cloud.Route.Crop.Target0834
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0834Block0000
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((834,420,0,0),[(68384298269608258,69563337894946331),(343100530973379353,346637649849393573),(4421398595017775,5305678314021330),(0,2719696793371278),(-7803612254326228,-7534522176590841),(-2719696793371279,0),(-8610882487532389,-6476514934850751),(-679924198342820,0),(0,269090077735387)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0834.rows batchQueries = true := by native_decide
theorem linksP834L420S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P834L420S0O0.localLedger k = some b → Target0834.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P834L420S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0834Block0000
