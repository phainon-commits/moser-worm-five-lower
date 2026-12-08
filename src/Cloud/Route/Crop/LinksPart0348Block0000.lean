import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0348Block0000
import Cloud.Route.Crop.Target0348
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0348Block0000
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((348,26,1,0),[(0,4716158501352293),(127336279536511924,134410517288540364),(0,7074237752028440),(0,2719696793371278),(2152720621883097,4305441243766194),(-5439393586742557,-2719696793371279),(1471684124504309,4305441243766194),(0,5439393586742556),(-2152720621883098,0)]),((348,26,2,0),[(0,4716158501352293),(127336279536511924,134410517288540364),(0,7074237752028440),(0,2719696793371278),(2152720621883097,4305441243766194),(-2719696793371279,0),(1307291929466180,4305441243766194),(0,5439393586742556),(-2152720621883098,0)]),((348,26,3,0),[(0,4716158501352293),(134410517288540364,141484755040568805),(0,7074237752028440),(0,2719696793371278),(2152720621883097,4305441243766194),(-5439393586742557,-2719696793371279),(2726634858813220,4305441243766194),(0,5439393586742556),(-2152720621883098,0)]),((348,26,4,0),[(0,4716158501352293),(134410517288540364,141484755040568805),(0,7074237752028440),(0,2719696793371278),(2152720621883097,4305441243766194),(-2719696793371279,0),(2562242663775091,4305441243766194),(0,5439393586742556),(-2152720621883098,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0348.rows batchQueries = true := by native_decide
theorem linksP348L26S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P348L26S1O0.localLedger k = some b → Target0348.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P348L26S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP348L26S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P348L26S2O0.localLedger k = some b → Target0348.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P348L26S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP348L26S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P348L26S3O0.localLedger k = some b → Target0348.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P348L26S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP348L26S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P348L26S4O0.localLedger k = some b → Target0348.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P348L26S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0348Block0000
