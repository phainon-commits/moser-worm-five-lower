import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0521Block0001
import Cloud.Route.Crop.Target0521
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0521Block0001
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((521,301,2,0),[(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(0,7074237752028440),(-9518938776799475,-8839014578456656),(0,538180155470774),(-10878787173485114,-5439393586742557),(-3220991026742008,0),(-5439393586742557,0),(-3704968018825572,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0521.rows batchQueries = true := by native_decide
theorem linksP521L301S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P521L301S2O0.localLedger k = some b → Target0521.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P521L301S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0521Block0001
