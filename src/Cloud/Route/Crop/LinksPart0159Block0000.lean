import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0159Block0000
import Cloud.Route.Crop.Target0159
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0159Block0000
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((159,275,0,0),[(0,18864634005409174),(0,14148475504056880),(196310097618789216,198078657056796327),(-21757574346970227,-16318180760227671),(8610882487532388,16628894546871096),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(0,5439393586742556),(8610882487532388,17221764975064777)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0159.rows batchQueries = true := by native_decide
theorem linksP159L275S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P159L275S0O0.localLedger k = some b → Target0159.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P159L275S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP159L275S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P159L275S1O0.localLedger k = some b → Target0159.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P159L275S1O0.localLedger at h
  simp at h
theorem linksP159L275S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P159L275S2O0.localLedger k = some b → Target0159.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P159L275S2O0.localLedger at h
  simp at h
theorem linksP159L275S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P159L275S3O0.localLedger k = some b → Target0159.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P159L275S3O0.localLedger at h
  simp at h
theorem linksP159L275S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P159L275S4O0.localLedger k = some b → Target0159.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P159L275S4O0.localLedger at h
  simp at h
theorem linksP159L275S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P159L275S5O0.localLedger k = some b → Target0159.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P159L275S5O0.localLedger at h
  simp at h
theorem linksP159L275S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P159L275S6O0.localLedger k = some b → Target0159.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P159L275S6O0.localLedger at h
  simp at h
theorem linksP159L275S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P159L275S7O0.localLedger k = some b → Target0159.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P159L275S7O0.localLedger at h
  simp at h
theorem linksP159L275S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P159L275S8O0.localLedger k = some b → Target0159.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P159L275S8O0.localLedger at h
  simp at h
theorem linksP159L275S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P159L275S9O0.localLedger k = some b → Target0159.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P159L275S9O0.localLedger at h
  simp at h
theorem linksP159L275S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P159L275S10O0.localLedger k = some b → Target0159.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P159L275S10O0.localLedger at h
  simp at h
theorem linksP159L275S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P159L275S11O0.localLedger k = some b → Target0159.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P159L275S11O0.localLedger at h
  simp at h
theorem linksP159L439S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P159L439S0O0.localLedger k = some b → Target0159.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P159L439S0O0.localLedger at h
  simp at h
theorem linksP159L439S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P159L439S2O0.localLedger k = some b → Target0159.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P159L439S2O0.localLedger at h
  simp at h
theorem linksP159L439S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P159L439S3O0.localLedger k = some b → Target0159.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P159L439S3O0.localLedger at h
  simp at h
theorem linksP159L738S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P159L738S0O0.localLedger k = some b → Target0159.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P159L738S0O0.localLedger at h
  simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0159Block0000
