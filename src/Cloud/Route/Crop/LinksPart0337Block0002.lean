import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0337Block0002
import Cloud.Route.Crop.Target0337
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0337Block0002
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((337,38,13,0),[(56593902016227524,66026219018932111),(206921454246831877,208690013684838987),(0,7074237752028440),(8159090380113834,10878787173485113),(-4305441243766195,-615506600784755),(-2039772595028460,-1359848396685640),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-4305441243766195,0)]),((337,38,14,0),[(56593902016227524,66026219018932111),(206921454246831877,208690013684838987),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(-4305441243766195,-63011483682406),(-2039772595028460,-1359848396685640),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-4305441243766195,0)]),((337,38,15,0),[(56593902016227524,66026219018932111),(206921454246831877,208690013684838987),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(-4305441243766195,-63002116195181),(-2039772595028460,-1359848396685640),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-4305441243766195,0)]),((337,38,16,0),[(56593902016227524,66026219018932111),(206921454246831877,208690013684838987),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(-4305441243766195,-615517409423861),(-2039772595028460,-1359848396685640),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-4305441243766195,0)]),((337,38,17,0),[(56593902016227524,66026219018932111),(206921454246831877,208690013684838987),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(-4305441243766195,-615508041936636),(-2039772595028460,-1359848396685640),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-4305441243766195,0)]),((337,65,0,0),[(56593902016227524,61310060517579817),(205152894808824767,208690013684838987),(0,3537118876014220),(8159090380113834,10878787173485113),(-5613699465568424,-4305441243766195),(-1359848396685640,0),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-2690900777353873,-2152720621883098)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0337.rows batchQueries = true := by native_decide
theorem linksP337L38S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P337L38S13O0.localLedger k = some b → Target0337.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P337L38S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP337L38S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P337L38S14O0.localLedger k = some b → Target0337.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P337L38S14O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP337L38S15O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P337L38S15O0.localLedger k = some b → Target0337.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P337L38S15O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP337L38S16O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P337L38S16O0.localLedger k = some b → Target0337.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P337L38S16O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP337L38S17O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P337L38S17O0.localLedger k = some b → Target0337.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P337L38S17O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP337L65S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P337L65S0O0.localLedger k = some b → Target0337.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P337L65S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP337L164S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P337L164S1O0.localLedger k = some b → Target0337.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P337L164S1O0.localLedger at h
  simp at h
theorem linksP337L164S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P337L164S2O0.localLedger k = some b → Target0337.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P337L164S2O0.localLedger at h
  simp at h
theorem linksP337L164S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P337L164S3O0.localLedger k = some b → Target0337.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P337L164S3O0.localLedger at h
  simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0337Block0002
