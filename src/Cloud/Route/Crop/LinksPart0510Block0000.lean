import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0510Block0000
import Cloud.Route.Crop.Target0510
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0510Block0000
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((510,59,0,0),[(0,2358079250676146),(120262041784483484,127336279536511924),(225491328345906533,226375608064910089),(10878787173485113,13598483966856391),(2152720621883097,4305441243766194),(5439393586742556,8159090380113834),(2152720621883097,4305441243766194),(2719696793371278,5439393586742556),(0,3932745676459164)]),((510,59,1,0),[(0,4716158501352293),(120262041784483484,127336279536511924),(222838489188895868,226375608064910089),(10878787173485113,13598483966856391),(2152720621883097,4305441243766194),(8159090380113834,10878787173485113),(432494723447226,4305441243766194),(2719696793371278,5439393586742556),(0,4305441243766194)]),((510,131,1,0),[(0,2358079250676146),(113187804032455044,120262041784483484),(224607048626902978,226375608064910089),(19037877553598947,21757574346970226),(6458161865649291,8610882487532388),(10878787173485113,13598483966856391),(4313628427600783,8610882487532388),(5439393586742556,6799241983428195),(0,2152720621883097)]),((510,131,2,0),[(0,4716158501352293),(120262041784483484,127336279536511924),(222838489188895868,226375608064910089),(19037877553598947,21757574346970226),(6458161865649291,8610882487532388),(10878787173485113,16318180760227669),(4447222486371161,8610882487532388),(5439393586742556,8159090380113834),(0,2152720621883097)]),((510,131,3,0),[(0,4716158501352293),(113187804032455044,120262041784483484),(222838489188895868,226375608064910089),(19037877553598947,21757574346970226),(6458161865649291,8610882487532388),(16318180760227669,21757574346970226),(4787840895116268,8610882487532388),(5439393586742556,8159090380113834),(0,2152720621883097)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0510.rows batchQueries = true := by native_decide
theorem linksP510L59S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P510L59S0O0.localLedger k = some b → Target0510.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P510L59S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP510L59S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P510L59S1O0.localLedger k = some b → Target0510.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P510L59S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP510L131S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P510L131S1O0.localLedger k = some b → Target0510.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P510L131S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP510L131S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P510L131S2O0.localLedger k = some b → Target0510.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P510L131S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP510L131S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P510L131S3O0.localLedger k = some b → Target0510.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P510L131S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0510Block0000
