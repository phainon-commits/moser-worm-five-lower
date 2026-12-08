import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0782Block0002
import Cloud.Route.Crop.Target0782
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0782Block0002
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((782,1269,1,0),[(9432317002704587,11790396253380733),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,15254485292014228),(-21757574346970227,-10878787173485114),(2296159909726877,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((782,1269,5,0),[(9432317002704587,18864634005409174),(339563412097365133,353711887601422013),(0,7074237752028440),(-21757574346970227,-10878787173485114),(8610882487532388,15338014455022994),(-10878787173485114,0),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((782,1269,12,0),[(9432317002704587,18864634005409174),(339563412097365133,353711887601422013),(0,7074237752028440),(-10878787173485114,0),(8610882487532388,14816823318498542),(-10878787173485114,0),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0782.rows batchQueries = true := by native_decide
theorem linksP782L1269S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P782L1269S1O0.localLedger k = some b → Target0782.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P782L1269S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP782L1269S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P782L1269S2O0.localLedger k = some b → Target0782.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P782L1269S2O0.localLedger at h
  simp at h
theorem linksP782L1269S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P782L1269S3O0.localLedger k = some b → Target0782.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P782L1269S3O0.localLedger at h
  simp at h
theorem linksP782L1269S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P782L1269S4O0.localLedger k = some b → Target0782.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P782L1269S4O0.localLedger at h
  simp at h
theorem linksP782L1269S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P782L1269S5O0.localLedger k = some b → Target0782.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P782L1269S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP782L1269S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P782L1269S6O0.localLedger k = some b → Target0782.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P782L1269S6O0.localLedger at h
  simp at h
theorem linksP782L1269S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P782L1269S7O0.localLedger k = some b → Target0782.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P782L1269S7O0.localLedger at h
  simp at h
theorem linksP782L1269S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P782L1269S8O0.localLedger k = some b → Target0782.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P782L1269S8O0.localLedger at h
  simp at h
theorem linksP782L1269S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P782L1269S9O0.localLedger k = some b → Target0782.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P782L1269S9O0.localLedger at h
  simp at h
theorem linksP782L1269S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P782L1269S10O0.localLedger k = some b → Target0782.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P782L1269S10O0.localLedger at h
  simp at h
theorem linksP782L1269S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P782L1269S11O0.localLedger k = some b → Target0782.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P782L1269S11O0.localLedger at h
  simp at h
theorem linksP782L1269S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P782L1269S12O0.localLedger k = some b → Target0782.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P782L1269S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP782L1269S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P782L1269S13O0.localLedger k = some b → Target0782.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P782L1269S13O0.localLedger at h
  simp at h
theorem linksP782L1269S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P782L1269S14O0.localLedger k = some b → Target0782.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P782L1269S14O0.localLedger at h
  simp at h
theorem linksP782L1269S15O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P782L1269S15O0.localLedger k = some b → Target0782.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P782L1269S15O0.localLedger at h
  simp at h
theorem linksP782L1269S16O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P782L1269S16O0.localLedger k = some b → Target0782.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P782L1269S16O0.localLedger at h
  simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0782Block0002
