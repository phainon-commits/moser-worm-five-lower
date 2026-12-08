import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0337Block0000
import Cloud.Route.Crop.Target0337
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0337Block0000
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((337,30,0,0),[(56593902016227524,75458536021636699),(205152894808824767,212227132560853208),(0,14148475504056880),(0,5439393586742556),(-8587855042205688,0),(-679924198342820,0),(-6996342021120067,-6458161865649292),(5439393586742556,10878787173485113),(-7116400781426360,0)]),((337,30,1,0),[(56593902016227524,75458536021636699),(205152894808824767,212227132560853208),(0,14148475504056880),(0,5439393586742556),(-8587731103143943,0),(-679924198342820,0),(-6996342021120067,-6458161865649292),(0,5439393586742556),(-8610882487532389,0)]),((337,30,6,0),[(56593902016227524,75458536021636699),(205152894808824767,212227132560853208),(0,14148475504056880),(16318180760227669,21757574346970226),(-8133221343566249,0),(-1359848396685640,0),(-8610882487532389,-6458161865649292),(0,10878787173485113),(-8610882487532389,0)]),((337,33,0,0),[(56593902016227524,66026219018932111),(205152894808824767,206921454246831877),(0,7074237752028440),(2719696793371278,5439393586742556),(-4305441243766195,-912196538476519),(-1699810495857050,-1359848396685640),(-5919981710178518,-5381801554707744),(0,5439393586742556),(-4305441243766195,0)]),((337,33,2,0),[(66026219018932111,75458536021636699),(205152894808824767,206921454246831877),(7074237752028440,14148475504056880),(0,5439393586742556),(-4305441243766195,-820558734410665),(-2719696793371279,-1359848396685640),(-6458161865649292,-5381801554707744),(0,5439393586742556),(-4305441243766195,0)]),((337,33,3,0),[(56593902016227524,66026219018932111),(205152894808824767,206921454246831877),(0,7074237752028440),(5439393586742556,10878787173485113),(-8355127027861690,-4305441243766195),(-2719696793371279,-1359848396685640),(-6458161865649292,-5381801554707744),(0,5439393586742556),(-4305441243766195,0)]),((337,33,4,0),[(56593902016227524,66026219018932111),(205152894808824767,206921454246831877),(7074237752028440,14148475504056880),(5439393586742556,10878787173485113),(-8355124145557929,-4305441243766195),(-2719696793371279,-1359848396685640),(-6458161865649292,-5381801554707744),(0,5439393586742556),(-4305441243766195,0)]),((337,35,0,0),[(56593902016227524,66026219018932111),(207805733965835432,208690013684838987),(0,7074237752028440),(3860842285672476,5439393586742556),(-5255617898908226,-4305441243766195),(-1699810495857050,-1359848396685640),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]),((337,35,1,0),[(56593902016227524,66026219018932111),(206921454246831877,207805733965835432),(0,7074237752028440),(3967178397770187,5439393586742556),(-5199240037332951,-4305441243766195),(-1699810495857050,-1359848396685640),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]),((337,35,2,0),[(56593902016227524,66026219018932111),(207805733965835432,208690013684838987),(0,7074237752028440),(3515927082594888,5439393586742556),(-5473228950599007,-4305441243766195),(-2039772595028460,-1699810495857050),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]),((337,35,3,0),[(56593902016227524,66026219018932111),(206921454246831877,208690013684838987),(0,7074237752028440),(2719696793371278,5439393586742556),(-6730631804833028,-4305441243766195),(-2039772595028460,-1359848396685640),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-3172771525963707,0)]),((337,35,4,0),[(66026219018932111,75458536021636699),(206921454246831877,208690013684838987),(0,7074237752028440),(0,2719696793371278),(-6196973263388134,-4305441243766195),(-2039772595028460,-1359848396685640),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-4305441243766195,0)]),((337,35,5,0),[(66026219018932111,75458536021636699),(206921454246831877,208690013684838987),(0,7074237752028440),(0,2719696793371278),(-6197001365849808,-4305441243766195),(-2039772595028460,-1359848396685640),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-2573319357130602,0)]),((337,35,6,0),[(66026219018932111,75458536021636699),(206921454246831877,208690013684838987),(0,7074237752028440),(2719696793371278,5439393586742556),(-6164522846489093,-4305441243766195),(-2039772595028460,-1359848396685640),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-4305441243766195,0)]),((337,35,7,0),[(66026219018932111,75458536021636699),(206921454246831877,208690013684838987),(0,7074237752028440),(2719696793371278,5439393586742556),(-6164558154710172,-4305441243766195),(-2039772595028460,-1359848396685640),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-4168441743101584,0)]),((337,35,8,0),[(66026219018932111,75458536021636699),(206921454246831877,208690013684838987),(7074237752028440,14148475504056880),(0,2719696793371278),(-6196973263388134,-4305441243766195),(-2039772595028460,-1359848396685640),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-3957075923086071,-341765565642190)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0337.rows batchQueries = true := by native_decide
theorem linksP337L30S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P337L30S0O0.localLedger k = some b → Target0337.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P337L30S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP337L30S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P337L30S1O0.localLedger k = some b → Target0337.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P337L30S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP337L30S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P337L30S6O0.localLedger k = some b → Target0337.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P337L30S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP337L33S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P337L33S0O0.localLedger k = some b → Target0337.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P337L33S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP337L33S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P337L33S2O0.localLedger k = some b → Target0337.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P337L33S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP337L33S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P337L33S3O0.localLedger k = some b → Target0337.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P337L33S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP337L33S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P337L33S4O0.localLedger k = some b → Target0337.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P337L33S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP337L35S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P337L35S0O0.localLedger k = some b → Target0337.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P337L35S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP337L35S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P337L35S1O0.localLedger k = some b → Target0337.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P337L35S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP337L35S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P337L35S2O0.localLedger k = some b → Target0337.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P337L35S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP337L35S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P337L35S3O0.localLedger k = some b → Target0337.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P337L35S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP337L35S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P337L35S4O0.localLedger k = some b → Target0337.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P337L35S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP337L35S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P337L35S5O0.localLedger k = some b → Target0337.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P337L35S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP337L35S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P337L35S6O0.localLedger k = some b → Target0337.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P337L35S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP337L35S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P337L35S7O0.localLedger k = some b → Target0337.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P337L35S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP337L35S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P337L35S8O0.localLedger k = some b → Target0337.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P337L35S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0337Block0000
