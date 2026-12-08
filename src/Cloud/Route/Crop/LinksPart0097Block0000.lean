import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0097Block0000
import Cloud.Route.Crop.Target0097
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0097Block0000
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((97,112,7,0),[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(0,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-12624143157841712,-10763603109415486),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]),((97,174,0,0),[(56593902016227524,66026219018932111),(82238013867330617,83122293586334172),(0,7074237752028440),(10878787173485113,13598483966856391),(-4305441243766195,-197022035346323),(0,2719696793371278),(-5381801554707744,-4843621399236970),(-2719696793371279,0),(-4305441243766195,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0097.rows batchQueries = true := by native_decide
theorem linksP97L105S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P97L105S0O0.localLedger k = some b → Target0097.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P97L105S0O0.localLedger at h
  simp at h
theorem linksP97L105S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P97L105S1O0.localLedger k = some b → Target0097.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P97L105S1O0.localLedger at h
  simp at h
theorem linksP97L105S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P97L105S2O0.localLedger k = some b → Target0097.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P97L105S2O0.localLedger at h
  simp at h
theorem linksP97L105S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P97L105S5O0.localLedger k = some b → Target0097.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P97L105S5O0.localLedger at h
  simp at h
theorem linksP97L112S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P97L112S0O0.localLedger k = some b → Target0097.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P97L112S0O0.localLedger at h
  simp at h
theorem linksP97L112S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P97L112S1O0.localLedger k = some b → Target0097.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P97L112S1O0.localLedger at h
  simp at h
theorem linksP97L112S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P97L112S2O0.localLedger k = some b → Target0097.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P97L112S2O0.localLedger at h
  simp at h
theorem linksP97L112S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P97L112S3O0.localLedger k = some b → Target0097.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P97L112S3O0.localLedger at h
  simp at h
theorem linksP97L112S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P97L112S5O0.localLedger k = some b → Target0097.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P97L112S5O0.localLedger at h
  simp at h
theorem linksP97L112S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P97L112S7O0.localLedger k = some b → Target0097.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P97L112S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP97L112S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P97L112S9O0.localLedger k = some b → Target0097.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P97L112S9O0.localLedger at h
  simp at h
theorem linksP97L155S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P97L155S0O0.localLedger k = some b → Target0097.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P97L155S0O0.localLedger at h
  simp at h
theorem linksP97L155S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P97L155S1O0.localLedger k = some b → Target0097.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P97L155S1O0.localLedger at h
  simp at h
theorem linksP97L155S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P97L155S2O0.localLedger k = some b → Target0097.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P97L155S2O0.localLedger at h
  simp at h
theorem linksP97L155S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P97L155S7O0.localLedger k = some b → Target0097.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P97L155S7O0.localLedger at h
  simp at h
theorem linksP97L174S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P97L174S0O0.localLedger k = some b → Target0097.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P97L174S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0097Block0000
