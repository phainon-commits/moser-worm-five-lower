import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0449Block0000
import Cloud.Route.Crop.Target0449
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0449Block0000
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((449,59,1,0),[(56593902016227524,75458536021636699),(205152894808824767,212227132560853208),(212227132560853208,226375608064910089),(0,5439393586742556),(-8596148871279454,-4305441243766195),(-679924198342820,0),(-6996342021120067,-6458161865649292),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]),((449,59,5,0),[(56593902016227524,75458536021636699),(205152894808824767,212227132560853208),(198078657056796327,212227132560853208),(10878787173485113,16318180760227669),(-8544577971802449,0),(-1359848396685640,0),(-8610882487532389,-6458161865649292),(-10878787173485114,-5439393586742557),(-8610882487532389,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0449.rows batchQueries = true := by native_decide
theorem linksP449L59S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P449L59S1O0.localLedger k = some b → Target0449.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P449L59S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP449L59S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P449L59S5O0.localLedger k = some b → Target0449.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P449L59S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP449L83S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P449L83S0O0.localLedger k = some b → Target0449.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P449L83S0O0.localLedger at h
  simp at h
theorem linksP449L83S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P449L83S1O0.localLedger k = some b → Target0449.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P449L83S1O0.localLedger at h
  simp at h
theorem linksP449L83S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P449L83S2O0.localLedger k = some b → Target0449.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P449L83S2O0.localLedger at h
  simp at h
theorem linksP449L83S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P449L83S3O0.localLedger k = some b → Target0449.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P449L83S3O0.localLedger at h
  simp at h
theorem linksP449L83S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P449L83S4O0.localLedger k = some b → Target0449.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P449L83S4O0.localLedger at h
  simp at h
theorem linksP449L83S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P449L83S5O0.localLedger k = some b → Target0449.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P449L83S5O0.localLedger at h
  simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0449Block0000
