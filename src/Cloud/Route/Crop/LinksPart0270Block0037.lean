import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0270Block0037
import Cloud.Route.Crop.Target0270
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0270Block0037
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((270,8585,2,0),[(0,1179039625338073),(120262041784483484,121146321503487039),(3537118876014220,5305678314021330),(-16318180760227671,-15638256561884852),(9149062643003162,9687242798473936),(-13598483966856393,-12238635570170754),(10763603109415485,11301783264886259),(-5439393586742557,-4079545190056918),(2223895510394060,3229080932824645)]),((270,8596,0,0),[(0,589519812669036),(121146321503487039,122030601222490594),(1768559438007110,3537118876014220),(-15638256561884852,-14958332363542032),(8610882487532388,9149062643003162),(-12238635570170754,-10878787173485114),(10763603109415485,11839963420357033),(-4079545190056918,-2719696793371279),(3293888812326417,4305441243766194)]),((270,8601,0,0),[(0,589519812669036),(120704181643985261,121146321503487039),(1768559438007110,3537118876014220),(-14958332363542032,-14278408165199213),(9418152720738549,9687242798473936),(-13598483966856393,-12918559768513574),(10763603109415485,11301783264886259),(-4759469388399738,-4079545190056918),(3561585656481081,4305441243766194)]),((270,8601,1,0),[(0,1179039625338073),(120262041784483484,121146321503487039),(1768559438007110,3537118876014220),(-14958332363542032,-14278408165199213),(9149062643003162,9687242798473936),(-12918559768513574,-12238635570170754),(10763603109415485,11301783264886259),(-5439393586742557,-4079545190056918),(3339099908553634,4305441243766194)]),((270,8601,2,0),[(0,1179039625338073),(120262041784483484,121146321503487039),(3537118876014220,5305678314021330),(-14958332363542032,-14278408165199213),(9149062643003162,9687242798473936),(-13598483966856393,-12918559768513574),(10763603109415485,11301783264886259),(-5439393586742557,-4079545190056918),(2489034309960377,3229080932824645)]),((270,8601,3,0),[(0,1179039625338073),(120262041784483484,121146321503487039),(3537118876014220,5305678314021330),(-14958332363542032,-14278408165199213),(9149062643003162,9687242798473936),(-12918559768513574,-12238635570170754),(10763603109415485,11301783264886259),(-5439393586742557,-4079545190056918),(2489045839175423,3229080932824645)]),((270,8611,0,0),[(0,589519812669036),(121146321503487039,122030601222490594),(1768559438007110,3537118876014220),(-14958332363542032,-14278408165199213),(8610882487532388,9149062643003162),(-12238635570170754,-10878787173485114),(10763603109415485,11839963420357033),(-4079545190056918,-2719696793371279),(3278286181489385,4305441243766194)]),((270,8618,0,0),[(0,589519812669036),(120704181643985261,121146321503487039),(1768559438007110,3537118876014220),(-14278408165199213,-13598483966856393),(9418152720738549,9687242798473936),(-13598483966856393,-12918559768513574),(10763603109415485,11301783264886259),(-4759469388399738,-4079545190056918),(3573763389873491,4305441243766194)]),((270,8618,1,0),[(0,1179039625338073),(120262041784483484,121146321503487039),(1768559438007110,3537118876014220),(-14278408165199213,-13598483966856393),(9149062643003162,9687242798473936),(-12918559768513574,-12238635570170754),(10763603109415485,11301783264886259),(-5439393586742557,-4079545190056918),(3323626981385870,4305441243766194)]),((270,8618,2,0),[(0,1179039625338073),(120262041784483484,121146321503487039),(3537118876014220,5305678314021330),(-14278408165199213,-13598483966856393),(9149062643003162,9687242798473936),(-13598483966856393,-12918559768513574),(10763603109415485,11301783264886259),(-5439393586742557,-4079545190056918),(2475558819299344,3229080932824645)]),((270,8618,3,0),[(0,1179039625338073),(120262041784483484,121146321503487039),(3537118876014220,5305678314021330),(-14278408165199213,-13598483966856393),(9149062643003162,9687242798473936),(-12918559768513574,-12238635570170754),(10763603109415485,11301783264886259),(-5439393586742557,-4079545190056918),(2475569627938450,3229080932824645)]),((270,8638,0,0),[(0,589519812669036),(121146321503487039,122030601222490594),(1768559438007110,3537118876014220),(-13598483966856393,-12918559768513574),(8610882487532388,9149062643003162),(-12238635570170754,-10878787173485114),(10763603109415485,11839963420357033),(-4079545190056918,-2719696793371279),(3245260744989921,4305441243766194)]),((270,8641,0,0),[(0,2358079250676146),(121146321503487039,122030601222490594),(3537118876014220,7074237752028440),(-12918559768513574,-12238635570170754),(9149062643003162,9687242798473936),(-14278408165199213,-13598483966856393),(10763603109415485,11839963420357033),(-5439393586742557,-4079545190056918),(2239650182754512,4305441243766194)]),((270,8641,1,0),[(0,2358079250676146),(120262041784483484,122030601222490594),(7074237752028440,10611356628042660),(-12918559768513574,-12238635570170754),(8610882487532388,9687242798473936),(-14958332363542032,-13598483966856393),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(595901170598916,2152720621883097)]),((270,8645,0,0),[(0,589519812669036),(120704181643985261,121146321503487039),(5305678314021330,7074237752028440),(-12918559768513574,-12238635570170754),(9418152720738549,9687242798473936),(-13598483966856393,-12238635570170754),(11301783264886259,11839963420357033),(-5439393586742557,-4079545190056918),(2325031225930053,3229080932824645)]),((270,8678,0,0),[(1179039625338073,2358079250676146),(122030601222490594,123799160660497704),(5305678314021330,7074237752028440),(-16318180760227671,-15638256561884852),(9014517604135468,9149062643003162),(-13598483966856393,-12238635570170754),(10763603109415485,11032693187150872),(-5439393586742557,-4079545190056918),(2218066051036392,3229080932824645)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0270.rows batchQueries = true := by native_decide
theorem linksP270L8585S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8585S2O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8585S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP270L8596S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8596S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8596S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP270L8601S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8601S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8601S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP270L8601S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8601S1O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8601S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP270L8601S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8601S2O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8601S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP270L8601S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8601S3O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8601S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP270L8611S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8611S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8611S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP270L8618S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8618S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8618S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP270L8618S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8618S1O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8618S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP270L8618S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8618S2O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8618S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP270L8618S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8618S3O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8618S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP270L8638S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8638S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8638S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP270L8641S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8641S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8641S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP270L8641S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8641S1O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8641S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP270L8645S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8645S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8645S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP270L8678S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8678S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8678S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0270Block0037
