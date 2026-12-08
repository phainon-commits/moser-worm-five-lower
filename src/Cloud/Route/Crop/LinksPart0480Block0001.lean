import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0480Block0001
import Cloud.Route.Crop.Target0480
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0480Block0001
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((480,52,7,0),[(56593902016227524,75458536021636699),(113187804032455044,127336279536511924),(183930181552739446,198078657056796327),(0,10878787173485113),(-8570723349223171,0),(10878787173485113,21757574346970226),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0)]),((480,292,0,0),[(56593902016227524,75458536021636699),(127336279536511924,141484755040568805),(196310097618789216,198078657056796327),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(5439393586742556,10878787173485113),(-14821755660810438,-8610882487532389),(-5439393586742557,0),(-17221764975064777,-8610882487532389)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0480.rows batchQueries = true := by native_decide
theorem linksP480L52S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P480L52S7O0.localLedger k = some b → Target0480.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P480L52S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP480L52S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P480L52S12O0.localLedger k = some b → Target0480.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P480L52S12O0.localLedger at h
  simp at h
theorem linksP480L52S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P480L52S13O0.localLedger k = some b → Target0480.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P480L52S13O0.localLedger at h
  simp at h
theorem linksP480L52S16O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P480L52S16O0.localLedger k = some b → Target0480.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P480L52S16O0.localLedger at h
  simp at h
theorem linksP480L292S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P480L292S0O0.localLedger k = some b → Target0480.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P480L292S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP480L292S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P480L292S1O0.localLedger k = some b → Target0480.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P480L292S1O0.localLedger at h
  simp at h
theorem linksP480L292S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P480L292S2O0.localLedger k = some b → Target0480.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P480L292S2O0.localLedger at h
  simp at h
theorem linksP480L292S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P480L292S3O0.localLedger k = some b → Target0480.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P480L292S3O0.localLedger at h
  simp at h
theorem linksP480L292S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P480L292S4O0.localLedger k = some b → Target0480.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P480L292S4O0.localLedger at h
  simp at h
theorem linksP480L292S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P480L292S5O0.localLedger k = some b → Target0480.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P480L292S5O0.localLedger at h
  simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0480Block0001
