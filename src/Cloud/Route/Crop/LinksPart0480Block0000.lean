import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0480Block0000
import Cloud.Route.Crop.Target0480
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0480Block0000
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((480,36,0,0),[(66026219018932111,75458536021636699),(113187804032455044,127336279536511924),(196310097618789216,198078657056796327),(5439393586742556,10878787173485113),(-15716886799290956,-8610882487532389),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(-16318180760227671,-10878787173485114),(-17221764975064777,-8610882487532389)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0480.rows batchQueries = true := by native_decide
theorem linksP480L34S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P480L34S2O0.localLedger k = some b → Target0480.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P480L34S2O0.localLedger at h
  simp at h
theorem linksP480L34S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P480L34S3O0.localLedger k = some b → Target0480.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P480L34S3O0.localLedger at h
  simp at h
theorem linksP480L34S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P480L34S4O0.localLedger k = some b → Target0480.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P480L34S4O0.localLedger at h
  simp at h
theorem linksP480L34S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P480L34S5O0.localLedger k = some b → Target0480.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P480L34S5O0.localLedger at h
  simp at h
theorem linksP480L36S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P480L36S0O0.localLedger k = some b → Target0480.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P480L36S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP480L36S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P480L36S4O0.localLedger k = some b → Target0480.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P480L36S4O0.localLedger at h
  simp at h
theorem linksP480L36S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P480L36S5O0.localLedger k = some b → Target0480.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P480L36S5O0.localLedger at h
  simp at h
theorem linksP480L36S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P480L36S6O0.localLedger k = some b → Target0480.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P480L36S6O0.localLedger at h
  simp at h
theorem linksP480L36S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P480L36S7O0.localLedger k = some b → Target0480.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P480L36S7O0.localLedger at h
  simp at h
theorem linksP480L36S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P480L36S8O0.localLedger k = some b → Target0480.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P480L36S8O0.localLedger at h
  simp at h
theorem linksP480L36S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P480L36S9O0.localLedger k = some b → Target0480.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P480L36S9O0.localLedger at h
  simp at h
theorem linksP480L52S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P480L52S0O0.localLedger k = some b → Target0480.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P480L52S0O0.localLedger at h
  simp at h
theorem linksP480L52S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P480L52S2O0.localLedger k = some b → Target0480.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P480L52S2O0.localLedger at h
  simp at h
theorem linksP480L52S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P480L52S4O0.localLedger k = some b → Target0480.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P480L52S4O0.localLedger at h
  simp at h
theorem linksP480L52S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P480L52S5O0.localLedger k = some b → Target0480.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P480L52S5O0.localLedger at h
  simp at h
theorem linksP480L52S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P480L52S6O0.localLedger k = some b → Target0480.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P480L52S6O0.localLedger at h
  simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0480Block0000
