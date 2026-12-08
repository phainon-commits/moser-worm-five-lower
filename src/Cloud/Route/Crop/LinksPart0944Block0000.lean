import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0944Block0000
import Cloud.Route.Crop.Target0944
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0944Block0000
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((944,126,0,0),[(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(224607048626902978,226375608064910089),(-2719696793371279,-1359848396685640),(-10124259856522984,-8610882487532389),(0,2719696793371278),(-12916323731298583,-8715288897261763),(0,2719696793371278),(-4843621399236970,-4305441243766195)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0944.rows batchQueries = true := by native_decide
theorem linksP944L126S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P944L126S0O0.localLedger k = some b → Target0944.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P944L126S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP944L126S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P944L126S3O0.localLedger k = some b → Target0944.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P944L126S3O0.localLedger at h
  simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0944Block0000
