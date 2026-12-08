import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0270Block0040
import Cloud.Route.Crop.Target0270
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0270Block0040
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((270,9116,1,0),[(1179039625338073,2358079250676146),(121146321503487039,122030601222490594),(3537118876014220,7074237752028440),(-13598483966856393,-12918559768513574),(9687242798473936,10225422953944710),(-12238635570170754,-10878787173485114),(11839963420357033,12378143575827807),(-5439393586742557,-2719696793371279),(2658705444337725,4305441243766194)]),((270,9123,0,0),[(1179039625338073,1768559438007109),(121146321503487039,122030601222490594),(3537118876014220,7074237752028440),(-12918559768513574,-12238635570170754),(9956332876209323,10225422953944710),(-13598483966856393,-12238635570170754),(11839963420357033,12109053498092420),(-5439393586742557,-4079545190056918),(2757389039948607,4305441243766194)]),((270,9123,1,0),[(1179039625338073,2358079250676146),(121146321503487039,122030601222490594),(3537118876014220,7074237752028440),(-12918559768513574,-12238635570170754),(9687242798473936,10225422953944710),(-12238635570170754,-10878787173485114),(11839963420357033,12378143575827807),(-5439393586742557,-2719696793371279),(2648965419351618,4305441243766194)]),((270,9129,0,0),[(1179039625338073,1768559438007109),(121146321503487039,122030601222490594),(3537118876014220,7074237752028440),(-12238635570170754,-11558711371827934),(9956332876209323,10225422953944710),(-13598483966856393,-12238635570170754),(11839963420357033,12109053498092420),(-5439393586742557,-4079545190056918),(2866883436393000,4305441243766194)]),((270,9129,1,0),[(1179039625338073,2358079250676146),(121146321503487039,122030601222490594),(3537118876014220,7074237752028440),(-12238635570170754,-11558711371827934),(9687242798473936,10225422953944710),(-12238635570170754,-10878787173485114),(11839963420357033,12378143575827807),(-5439393586742557,-2719696793371279),(2642106977551088,4305441243766194)]),((270,9135,0,0),[(1179039625338073,1768559438007109),(121146321503487039,122030601222490594),(3537118876014220,7074237752028440),(-11558711371827934,-10878787173485114),(9956332876209323,10225422953944710),(-13598483966856393,-12238635570170754),(11839963420357033,12109053498092420),(-5439393586742557,-4079545190056918),(3106287586824612,4305441243766194)]),((270,9135,1,0),[(1179039625338073,2358079250676146),(121146321503487039,122030601222490594),(3537118876014220,7074237752028440),(-11558711371827934,-10878787173485114),(9687242798473936,10225422953944710),(-12238635570170754,-10878787173485114),(11839963420357033,12378143575827807),(-5439393586742557,-2719696793371279),(2631956224278965,4305441243766194)]),((270,9349,0,0),[(0,2358079250676146),(123799160660497704,124241300519999481),(3537118876014220,7074237752028440),(-16318180760227671,-14958332363542032),(9687242798473936,10763603109415485),(-14958332363542032,-13598483966856393),(11839963420357033,12109053498092420),(-5439393586742557,-2719696793371279),(2410694734874223,4305441243766194)]),((270,9349,1,0),[(0,2358079250676146),(123799160660497704,124241300519999481),(3537118876014220,7074237752028440),(-16318180760227671,-14958332363542032),(9687242798473936,10763603109415485),(-16318180760227671,-14958332363542032),(11839963420357033,12109053498092420),(-5439393586742557,-2719696793371279),(2440782383264760,4305441243766194)]),((270,9349,8,0),[(0,2358079250676146),(123799160660497704,125567720098504814),(3537118876014220,7074237752028440),(-16318180760227671,-14958332363542032),(9687242798473936,10763603109415485),(-16318180760227671,-13598483966856393),(11839963420357033,12378143575827807),(-2719696793371279,0),(4305441243766194,5991639384569535)]),((270,9349,12,0),[(0,2358079250676146),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-16318180760227671,-14958332363542032),(9687242798473936,10763603109415485),(-16318180760227671,-13598483966856393),(11839963420357033,12378143575827807),(-5439393586742557,-2719696793371279),(4305441243766194,6122980922950287)]),((270,9350,0,0),[(0,2358079250676146),(123799160660497704,124241300519999481),(3537118876014220,7074237752028440),(-14958332363542032,-13598483966856393),(9687242798473936,10763603109415485),(-14958332363542032,-13598483966856393),(11839963420357033,12109053498092420),(-5439393586742557,-2719696793371279),(2400915078211395,4305441243766194)]),((270,9350,3,0),[(0,2358079250676146),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-14958332363542032,-13598483966856393),(9687242798473936,10763603109415485),(-16318180760227671,-13598483966856393),(11839963420357033,12378143575827807),(-2719696793371279,0),(2152720621883097,4154107325919619)]),((270,9350,10,0),[(0,2358079250676146),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-14958332363542032,-13598483966856393),(9687242798473936,10763603109415485),(-16041206500840623,-13598483966856393),(11839963420357033,12378143575827807),(-5439393586742557,-2997195271754951),(4305441243766194,5747667503251859)]),((270,9351,0,0),[(0,2358079250676146),(123799160660497704,124241300519999481),(3537118876014220,7074237752028440),(-13598483966856393,-12918559768513574),(9687242798473936,10763603109415485),(-14958332363542032,-13598483966856393),(11839963420357033,12109053498092420),(-5439393586742557,-2719696793371279),(2455157152699386,4305441243766194)]),((270,9351,3,0),[(0,2358079250676146),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-13598483966856393,-12918559768513574),(9687242798473936,10763603109415485),(-16011416450313463,-13598483966856393),(11839963420357033,12378143575827807),(-2719696793371279,-303118916231828),(2152720621883097,3617198986983614)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0270.rows batchQueries = true := by native_decide
theorem linksP270L9116S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L9116S1O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L9116S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP270L9123S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L9123S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L9123S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP270L9123S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L9123S1O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L9123S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP270L9129S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L9129S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L9129S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP270L9129S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L9129S1O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L9129S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP270L9135S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L9135S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L9135S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP270L9135S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L9135S1O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L9135S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP270L9349S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L9349S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L9349S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP270L9349S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L9349S1O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L9349S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP270L9349S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L9349S8O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L9349S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP270L9349S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L9349S12O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L9349S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP270L9350S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L9350S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L9350S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP270L9350S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L9350S3O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L9350S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP270L9350S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L9350S10O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L9350S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP270L9351S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L9351S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L9351S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP270L9351S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L9351S3O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L9351S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0270Block0040
