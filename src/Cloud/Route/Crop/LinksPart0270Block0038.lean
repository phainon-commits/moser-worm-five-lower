import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0270Block0038
import Cloud.Route.Crop.Target0270
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0270Block0038
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((270,8697,0,0),[(1179039625338073,2358079250676146),(122914880941494149,123799160660497704),(5305678314021330,7074237752028440),(-15638256561884852,-14958332363542032),(9014517604135468,9149062643003162),(-12918559768513574,-12238635570170754),(10763603109415485,11032693187150872),(-5439393586742557,-4079545190056918),(2671503593614801,3229080932824645)]),((270,8749,0,0),[(0,1179039625338073),(122030601222490594,123799160660497704),(1768559438007110,3537118876014220),(-13598483966856393,-12918559768513574),(9014517604135468,9149062643003162),(-12238635570170754,-10878787173485114),(10763603109415485,11032693187150872),(-4079545190056918,-2719696793371279),(3299009945534693,4305441243766194)]),((270,8813,0,0),[(2358079250676146,2947599063345182),(122914880941494149,123799160660497704),(5305678314021330,7074237752028440),(-14958332363542032,-14278408165199213),(9149062643003162,9687242798473936),(-12238635570170754,-10878787173485114),(10763603109415485,11301783264886259),(-5439393586742557,-4079545190056918),(2207188957216366,3229080932824645)]),((270,8845,0,0),[(2358079250676146,2947599063345182),(122030601222490594,123799160660497704),(8842797190035550,10611356628042660),(-12918559768513574,-12238635570170754),(9014517604135468,9149062643003162),(-13598483966856393,-12918559768513574),(10763603109415485,10898148148283178),(-5439393586742557,-4079545190056918),(2152720621883097,3214882704495413)]),((270,8853,1,0),[(2358079250676146,2947599063345182),(122030601222490594,123799160660497704),(8842797190035550,10611356628042660),(-12238635570170754,-11558711371827934),(9014517604135468,9149062643003162),(-13598483966856393,-12918559768513574),(10763603109415485,10898148148283178),(-5439393586742557,-4124231526855553),(2152720621883097,2950585537627458)]),((270,8873,4,0),[(2652839157010664,2947599063345182),(123799160660497704,124683440379501259),(7074237752028440,8842797190035550),(-15638256561884852,-14958332363542032),(9149062643003162,9418152720738549),(-11558711371827934,-10878787173485114),(10763603109415485,11301783264886259),(-5439393586742557,-4079545190056918),(2192242771061019,3229080932824645)]),((270,8942,3,0),[(0,2358079250676146),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(9687242798473936,10763603109415485),(-14958332363542032,-13598483966856393),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,4025194128457945)]),((270,8942,6,0),[(0,2358079250676146),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(9687242798473936,10763603109415485),(-14958332363542032,-13598483966856393),(10763603109415485,11839963420357033),(-4079545190056918,-2719696793371279),(4305441243766194,6300352131826528)]),((270,8963,0,0),[(0,1179039625338073),(121146321503487039,122030601222490594),(0,3537118876014220),(-16318180760227671,-14958332363542032),(10225422953944710,10763603109415485),(-12238635570170754,-10878787173485114),(11301783264886259,11839963420357033),(-4079545190056918,-2719696793371279),(3054780818606301,4305441243766194)]),((270,9033,2,0),[(2358079250676146,3537118876014219),(123799160660497704,124683440379501259),(7074237752028440,10611356628042660),(-14278408165199213,-13598483966856393),(9687242798473936,10225422953944710),(-14958332363542032,-13598483966856393),(11301783264886259,11839963420357033),(-4079545190056918,-2719696793371279),(2152720621883097,3829378337235816)]),((270,9034,2,0),[(3537118876014219,4716158501352293),(123799160660497704,124683440379501259),(7074237752028440,10611356628042660),(-14278408165199213,-13598483966856393),(9687242798473936,10225422953944710),(-14958332363542032,-13598483966856393),(10763603109415485,11839963420357033),(-4079545190056918,-2719696793371279),(2152720621883097,3781872206638491)]),((270,9043,0,0),[(0,1179039625338073),(123799160660497704,124683440379501259),(7074237752028440,8842797190035550),(-13598483966856393,-13258521867684984),(9687242798473936,10225422953944710),(-14448389214784918,-14278408165199213),(11301783264886259,11839963420357033),(-5439393586742557,-4079545190056918),(2191590649834976,3229080932824645)]),((270,9068,0,0),[(0,4716158501352293),(123799160660497704,124241300519999481),(0,3537118876014220),(-14958332363542032,-13598483966856393),(10225422953944710,10494513031680097),(-16089026802547954,-13598483966856393),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(3169437421087571,4305441243766194)]),((270,9068,8,0),[(0,4716158501352293),(123799160660497704,125567720098504814),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-2719696793371279,0),(4305441243766194,6007687331337722)]),((270,9068,10,0),[(0,4716158501352293),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(4305441243766194,6149265371527502)]),((270,9068,11,0),[(0,4716158501352293),(123799160660497704,125567720098504814),(10611356628042660,14148475504056880),(-16318180760227671,-13598483966856393),(10225422953944710,10763603109415485),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(4305441243766194,6348132801857137)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0270.rows batchQueries = true := by native_decide
theorem linksP270L8697S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8697S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8697S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP270L8749S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8749S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8749S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP270L8813S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8813S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8813S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP270L8845S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8845S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8845S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP270L8853S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8853S1O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8853S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP270L8873S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8873S4O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8873S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP270L8942S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8942S3O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8942S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP270L8942S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8942S6O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8942S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP270L8963S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8963S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8963S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP270L9033S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L9033S2O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L9033S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP270L9034S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L9034S2O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L9034S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP270L9043S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L9043S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L9043S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP270L9068S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L9068S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L9068S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP270L9068S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L9068S8O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L9068S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP270L9068S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L9068S10O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L9068S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP270L9068S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L9068S11O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L9068S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0270Block0038
