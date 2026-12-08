import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0465Block0000
import Cloud.Route.Crop.Target0465
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0465Block0000
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((465,70,0,0),[(56593902016227524,75458536021636699),(208690013684838987,212227132560853208),(212227132560853208,226375608064910089),(0,5439393586742556),(-8157289300550857,0),(-1359848396685640,0),(-6996342021120067,-6458161865649292),(0,5439393586742556),(-5995335939143681,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0465.rows batchQueries = true := by native_decide
theorem linksP465L70S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P465L70S0O0.localLedger k = some b → Target0465.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P465L70S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP465L70S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P465L70S2O0.localLedger k = some b → Target0465.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P465L70S2O0.localLedger at h
  simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0465Block0000
