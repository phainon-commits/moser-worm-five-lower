import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0723Block0001
import Cloud.Route.Crop.Target0723
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0723Block0001
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((723,712,6,0),[(56593902016227524,75458536021636699),(332489174345336692,339563412097365133),(219301370312881648,222838489188895868),(16318180760227669,21757574346970226),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-7244563859334099,0),(0,10878787173485113),(2152720621883097,4305441243766194)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0723.rows batchQueries = true := by native_decide
theorem linksP723L712S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P723L712S6O0.localLedger k = some b → Target0723.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P723L712S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0723Block0001
