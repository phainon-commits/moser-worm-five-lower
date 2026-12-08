import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0611Block0000
import Cloud.Route.Crop.Target0611
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0611Block0000
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((611,246,0,0),[(57772941641565597,58951981266903670),(325414936593308252,332489174345336692),(0,3537118876014220),(2719696793371278,5439393586742556),(-2690900777353873,-2152720621883098),(0,4363026790617545),(-4305441243766195,-2180423884486918),(-2719696793371279,0),(0,2152720621883097)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0611.rows batchQueries = true := by native_decide
theorem linksP611L246S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P611L246S0O0.localLedger k = some b → Target0611.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P611L246S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0611Block0000
