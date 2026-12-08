import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0159Block0002
import Cloud.Route.Crop.Target0159
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0159Block0002
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((159,974,2,0),[(0,2358079250676146),(91965090776369723,99039328528398163),(219301370312881648,226375608064910089),(-21757574346970227,-16318180760227671),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(12916323731298582,16744443222366556),(0,1359848396685639),(2152720621883097,4305441243766194)]),((159,974,5,0),[(0,2358079250676146),(99039328528398163,106113566280426603),(219301370312881648,226375608064910089),(-20734811915625970,-16318180760227671),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(12916323731298582,15521123610112475),(0,1359848396685639),(2152720621883097,4305441243766194)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0159.rows batchQueries = true := by native_decide
theorem linksP159L738S23O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P159L738S23O0.localLedger k = some b → Target0159.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P159L738S23O0.localLedger at h
  simp at h
theorem linksP159L738S25O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P159L738S25O0.localLedger k = some b → Target0159.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P159L738S25O0.localLedger at h
  simp at h
theorem linksP159L738S26O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P159L738S26O0.localLedger k = some b → Target0159.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P159L738S26O0.localLedger at h
  simp at h
theorem linksP159L974S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P159L974S1O0.localLedger k = some b → Target0159.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P159L974S1O0.localLedger at h
  simp at h
theorem linksP159L974S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P159L974S2O0.localLedger k = some b → Target0159.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P159L974S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP159L974S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P159L974S3O0.localLedger k = some b → Target0159.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P159L974S3O0.localLedger at h
  simp at h
theorem linksP159L974S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P159L974S5O0.localLedger k = some b → Target0159.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P159L974S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP159L974S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P159L974S6O0.localLedger k = some b → Target0159.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P159L974S6O0.localLedger at h
  simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0159Block0002
