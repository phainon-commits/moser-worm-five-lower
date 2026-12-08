import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0911Block0003
import Cloud.Route.Crop.Target0911
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0911Block0003
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((911,3370,1,0),[(9432317002704587,18864634005409174),(438602740625763297,452751216129820178),(198078657056796327,205152894808824767),(-21757574346970227,-21280155316520054),(12916323731298582,13132520292418399),(-22471129715962391,-21757574346970227),(12501082478167797,14606927473401402),(-1793927126193805,0),(12519495355172309,12916323731298582)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0911.rows batchQueries = true := by native_decide
theorem linksP911L3370S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P911L3370S0O0.localLedger k = some b → Target0911.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P911L3370S0O0.localLedger at h
  simp at h
theorem linksP911L3370S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P911L3370S1O0.localLedger k = some b → Target0911.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P911L3370S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0911Block0003
