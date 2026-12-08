import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0529Block0001
import Cloud.Route.Crop.Target0529
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0529Block0001
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((529,1271,11,0),[(70742377520284405,75458536021636699),(338679132378361577,339563412097365133),(3537118876014220,7074237752028440),(-1359848396685640,0),(-6458161865649292,-5919981710178518),(-2719696793371279,-1359848396685640),(-6458161865649292,-4322111768146868),(1359848396685639,2719696793371278),(-2152720621883098,0)]),((529,1271,12,0),[(70742377520284405,75458536021636699),(338679132378361577,339563412097365133),(3537118876014220,7074237752028440),(-1359848396685640,0),(-6458161865649292,-5919981710178518),(-1359848396685640,0),(-6458161865649292,-4455181247632650),(0,1359848396685639),(-2152720621883098,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0529.rows batchQueries = true := by native_decide
theorem linksP529L1271S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P529L1271S11O0.localLedger k = some b → Target0529.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P529L1271S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP529L1271S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P529L1271S12O0.localLedger k = some b → Target0529.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P529L1271S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0529Block0001
