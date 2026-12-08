import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0270Block0039
import Cloud.Route.Crop.Target0270
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0270Block0039
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((270,9068,12,0),[(0,4716158501352293),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(10225422953944710,10763603109415485),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-2719696793371279,0),(4305441243766194,6154534943379496)]),((270,9069,0,0),[(0,4716158501352293),(123799160660497704,124241300519999481),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(10225422953944710,10494513031680097),(-14958332363542032,-13598483966856393),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(2264816297472259,4305441243766194)]),((270,9069,3,0),[(0,4716158501352293),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(10225422953944710,10763603109415485),(-15866866754945559,-13598483966856393),(10763603109415485,11839963420357033),(-2719696793371279,-373291483609724),(2152720621883097,3579475395352878)]),((270,9070,0,0),[(0,4716158501352293),(123799160660497704,124241300519999481),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(10225422953944710,10494513031680097),(-14958332363542032,-13598483966856393),(10814987379723931,11839963420357033),(-5439393586742557,-2719696793371279),(2754591764148055,4305441243766194)]),((270,9070,1,0),[(0,4716158501352293),(123799160660497704,125567720098504814),(0,3537118876014220),(-12238635570170754,-10878787173485114),(10225422953944710,10763603109415485),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(2599479146070131,4305441243766194)]),((270,9070,3,0),[(0,4716158501352293),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(10225422953944710,10763603109415485),(-15988806218456242,-13598483966856393),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]),((270,9070,8,0),[(0,4716158501352293),(123799160660497704,125567720098504814),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(10225422953944710,10763603109415485),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-2719696793371279,0),(4305441243766194,6296898411344290)]),((270,9104,0,0),[(1179039625338073,1768559438007109),(121146321503487039,122030601222490594),(3537118876014220,7074237752028440),(-14958332363542032,-14278408165199213),(9956332876209323,10225422953944710),(-14958332363542032,-13598483966856393),(11839963420357033,12109053498092420),(-5439393586742557,-4079545190056918),(2780596629260403,4305441243766194)]),((270,9104,1,0),[(1179039625338073,2358079250676146),(121146321503487039,122030601222490594),(3537118876014220,7074237752028440),(-14958332363542032,-14278408165199213),(9687242798473936,10225422953944710),(-13598483966856393,-12238635570170754),(11839963420357033,12378143575827807),(-5439393586742557,-2719696793371279),(2676043222039190,4305441243766194)]),((270,9104,2,0),[(1179039625338073,2358079250676146),(121146321503487039,122030601222490594),(3537118876014220,7074237752028440),(-14958332363542032,-14278408165199213),(9687242798473936,10225422953944710),(-12238635570170754,-10878787173485114),(11839963420357033,12378143575827807),(-5439393586742557,-2719696793371279),(2676056912982058,4305441243766194)]),((270,9104,3,0),[(1179039625338073,2358079250676146),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-14958332363542032,-14278408165199213),(9687242798473936,10225422953944710),(-16318180760227671,-14958332363542032),(11839963420357033,12378143575827807),(-5439393586742557,-2719696793371279),(2152720621883097,4167917163816988)]),((270,9104,5,0),[(1179039625338073,2358079250676146),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-14958332363542032,-14278408165199213),(9687242798473936,10225422953944710),(-15654901415747649,-13598483966856393),(11839963420357033,12378143575827807),(-2719696793371279,-1359848396685640),(2152720621883097,3366584836647522)]),((270,9110,0,0),[(1179039625338073,1768559438007109),(121146321503487039,122030601222490594),(3537118876014220,7074237752028440),(-14278408165199213,-13598483966856393),(9956332876209323,10225422953944710),(-14958332363542032,-13598483966856393),(11839963420357033,12109053498092420),(-5439393586742557,-4079545190056918),(2795174601110216,4305441243766194)]),((270,9110,1,0),[(1179039625338073,2358079250676146),(121146321503487039,122030601222490594),(3537118876014220,7074237752028440),(-14278408165199213,-13598483966856393),(9687242798473936,10225422953944710),(-13598483966856393,-12238635570170754),(11839963420357033,12378143575827807),(-5439393586742557,-2719696793371279),(2666685822877425,4305441243766194)]),((270,9110,2,0),[(1179039625338073,2358079250676146),(121146321503487039,122030601222490594),(3537118876014220,7074237752028440),(-14278408165199213,-13598483966856393),(9687242798473936,10225422953944710),(-12238635570170754,-10878787173485114),(11839963420357033,12378143575827807),(-5439393586742557,-2719696793371279),(2666700234396233,4305441243766194)]),((270,9116,0,0),[(1179039625338073,1768559438007109),(121146321503487039,122030601222490594),(3537118876014220,7074237752028440),(-13598483966856393,-12918559768513574),(9956332876209323,10225422953944710),(-13598483966856393,-12238635570170754),(11839963420357033,12109053498092420),(-5439393586742557,-4079545190056918),(2765292316862687,4305441243766194)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0270.rows batchQueries = true := by native_decide
theorem linksP270L9068S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L9068S12O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L9068S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP270L9069S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L9069S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L9069S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP270L9069S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L9069S3O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L9069S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP270L9070S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L9070S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L9070S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP270L9070S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L9070S1O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L9070S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP270L9070S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L9070S3O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L9070S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP270L9070S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L9070S8O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L9070S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP270L9104S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L9104S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L9104S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP270L9104S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L9104S1O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L9104S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP270L9104S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L9104S2O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L9104S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP270L9104S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L9104S3O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L9104S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP270L9104S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L9104S5O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L9104S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP270L9110S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L9110S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L9110S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP270L9110S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L9110S1O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L9110S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP270L9110S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L9110S2O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L9110S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP270L9116S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L9116S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L9116S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0270Block0039
