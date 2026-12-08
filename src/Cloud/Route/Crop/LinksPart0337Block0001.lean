import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0337Block0001
import Cloud.Route.Crop.Target0337
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0337Block0001
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((337,35,9,0),[(66026219018932111,75458536021636699),(206921454246831877,208690013684838987),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(-6164522846489093,-4305441243766195),(-2039772595028460,-1359848396685640),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-4305441243766195,0)]),((337,35,12,0),[(56593902016227524,66026219018932111),(206921454246831877,208690013684838987),(7074237752028440,14148475504056880),(0,2719696793371278),(-4305441243766195,-268310774855866),(-2039772595028460,-1359848396685640),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-4305441243766195,0)]),((337,35,15,0),[(66026219018932111,75458536021636699),(206921454246831877,208690013684838987),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(-4305441243766195,-1831910845739016),(-2039772595028460,-1359848396685640),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-4305441243766195,0)]),((337,38,0,0),[(56593902016227524,66026219018932111),(207805733965835432,208690013684838987),(0,7074237752028440),(5439393586742556,8159090380113834),(-5602583861112133,-4305441243766195),(-1699810495857050,-1359848396685640),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]),((337,38,1,0),[(56593902016227524,66026219018932111),(206921454246831877,207805733965835432),(0,7074237752028440),(5439393586742556,8159090380113834),(-5575382839938756,-4305441243766195),(-1699810495857050,-1359848396685640),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]),((337,38,2,0),[(56593902016227524,66026219018932111),(207805733965835432,208690013684838987),(0,7074237752028440),(5439393586742556,8159090380113834),(-5543273255459515,-4305441243766195),(-2039772595028460,-1699810495857050),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]),((337,38,3,0),[(56593902016227524,66026219018932111),(206921454246831877,208690013684838987),(0,7074237752028440),(5439393586742556,8159090380113834),(-6685288843208721,-4305441243766195),(-2039772595028460,-1359848396685640),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-4305441243766195,0)]),((337,38,4,0),[(56593902016227524,66026219018932111),(206921454246831877,208690013684838987),(0,7074237752028440),(8159090380113834,10878787173485113),(-6078681355287650,-4305441243766195),(-2039772595028460,-1359848396685640),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-4305441243766195,0)]),((337,38,5,0),[(56593902016227524,66026219018932111),(206921454246831877,208690013684838987),(0,7074237752028440),(8159090380113834,10878787173485113),(-6078715942932788,-4305441243766195),(-2039772595028460,-1359848396685640),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-4125208627830708,0)]),((337,38,6,0),[(56593902016227524,66026219018932111),(206921454246831877,208690013684838987),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(-6685253534987643,-4305441243766195),(-2039772595028460,-1359848396685640),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-4305441243766195,0)]),((337,38,7,0),[(56593902016227524,66026219018932111),(206921454246831877,208690013684838987),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(-6685283078601198,-4305441243766195),(-2039772595028460,-1359848396685640),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-4305441243766195,0)]),((337,38,8,0),[(56593902016227524,66026219018932111),(206921454246831877,208690013684838987),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(-6078681355287650,-4305441243766195),(-2039772595028460,-1359848396685640),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-4305441243766195,0)]),((337,38,9,0),[(56593902016227524,66026219018932111),(206921454246831877,208690013684838987),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(-6078710178325265,-4305441243766195),(-2039772595028460,-1359848396685640),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-4305441243766195,0)]),((337,38,10,0),[(56593902016227524,66026219018932111),(206921454246831877,208690013684838987),(0,7074237752028440),(5439393586742556,8159090380113834),(-4305441243766195,-63011483682406),(-2039772595028460,-1359848396685640),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-4305441243766195,0)]),((337,38,11,0),[(56593902016227524,66026219018932111),(206921454246831877,208690013684838987),(0,7074237752028440),(5439393586742556,8159090380113834),(-4305441243766195,-63000675043300),(-2039772595028460,-1359848396685640),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-4305441243766195,0)]),((337,38,12,0),[(56593902016227524,66026219018932111),(206921454246831877,208690013684838987),(0,7074237752028440),(8159090380113834,10878787173485113),(-4305441243766195,-615517409423861),(-2039772595028460,-1359848396685640),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-4305441243766195,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0337.rows batchQueries = true := by native_decide
theorem linksP337L35S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P337L35S9O0.localLedger k = some b → Target0337.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P337L35S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP337L35S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P337L35S12O0.localLedger k = some b → Target0337.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P337L35S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP337L35S15O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P337L35S15O0.localLedger k = some b → Target0337.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P337L35S15O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP337L38S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P337L38S0O0.localLedger k = some b → Target0337.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P337L38S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP337L38S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P337L38S1O0.localLedger k = some b → Target0337.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P337L38S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP337L38S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P337L38S2O0.localLedger k = some b → Target0337.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P337L38S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP337L38S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P337L38S3O0.localLedger k = some b → Target0337.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P337L38S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP337L38S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P337L38S4O0.localLedger k = some b → Target0337.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P337L38S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP337L38S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P337L38S5O0.localLedger k = some b → Target0337.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P337L38S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP337L38S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P337L38S6O0.localLedger k = some b → Target0337.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P337L38S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP337L38S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P337L38S7O0.localLedger k = some b → Target0337.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P337L38S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP337L38S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P337L38S8O0.localLedger k = some b → Target0337.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P337L38S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP337L38S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P337L38S9O0.localLedger k = some b → Target0337.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P337L38S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP337L38S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P337L38S10O0.localLedger k = some b → Target0337.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P337L38S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP337L38S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P337L38S11O0.localLedger k = some b → Target0337.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P337L38S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP337L38S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P337L38S12O0.localLedger k = some b → Target0337.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P337L38S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0337Block0001
