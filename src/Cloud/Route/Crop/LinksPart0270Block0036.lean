import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0270Block0036
import Cloud.Route.Crop.Target0270
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0270Block0036
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((270,8563,14,0),[(1179039625338073,2358079250676146),(120262041784483484,122030601222490594),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(9687242798473936,10225422953944710),(-12238635570170754,-10878787173485114),(10225422953944710,10763603109415485),(-2719696793371279,-1359848396685640),(2152720621883097,3689326476887759)]),((270,8564,1,0),[(0,1179039625338073),(120262041784483484,121146321503487039),(0,3537118876014220),(-12238635570170754,-10878787173485114),(9687242798473936,10225422953944710),(-12238635570170754,-10878787173485114),(10225422953944710,10763603109415485),(-2719696793371279,-1359848396685640),(4305441243766194,6162343824845386)]),((270,8568,0,0),[(2358079250676146,2947599063345182),(121146321503487039,122030601222490594),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(9687242798473936,10225422953944710),(-12238635570170754,-10878787173485114),(10225422953944710,10763603109415485),(-5439393586742557,-2719696793371279),(1420461263206508,2152720621883097)]),((270,8568,1,0),[(2358079250676146,4716158501352293),(120262041784483484,122030601222490594),(0,3537118876014220),(-12238635570170754,-10878787173485114),(9687242798473936,10225422953944710),(-13598483966856393,-10878787173485114),(10225422953944710,10763603109415485),(-5439393586742557,-2719696793371279),(2454461076340979,4305441243766194)]),((270,8568,3,0),[(2358079250676146,4716158501352293),(120262041784483484,122030601222490594),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(9687242798473936,10225422953944710),(-13203930088685926,-10878787173485114),(10225422953944710,10763603109415485),(-2719696793371279,0),(1116020810700024,2152720621883097)]),((270,8568,4,0),[(2358079250676146,4716158501352293),(120262041784483484,122030601222490594),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(9687242798473936,10225422953944710),(-13598483966856393,-10878787173485114),(10225422953944710,10763603109415485),(-5439393586742557,-2719696793371279),(78962152698642,2152720621883097)]),((270,8568,6,0),[(2358079250676146,4716158501352293),(120262041784483484,122030601222490594),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(9687242798473936,10225422953944710),(-13598483966856393,-10878787173485114),(10225422953944710,10763603109415485),(-2719696793371279,0),(2152720621883097,3879146355709992)]),((270,8574,0,0),[(0,4716158501352293),(122030601222490594,123799160660497704),(0,3537118876014220),(-12238635570170754,-10878787173485114),(9687242798473936,9956332876209323),(-12238635570170754,-10878787173485114),(10494513031680097,10763603109415485),(-5439393586742557,-2719696793371279),(2653399123112772,4305441243766194)]),((270,8574,1,0),[(0,4716158501352293),(122030601222490594,123799160660497704),(0,3537118876014220),(-13598483966856393,-12238635570170754),(9687242798473936,9956332876209323),(-12238635570170754,-10878787173485114),(10494513031680097,10763603109415485),(-5439393586742557,-2719696793371279),(2607783783783002,4305441243766194)]),((270,8574,4,0),[(0,4716158501352293),(122030601222490594,123799160660497704),(10611356628042660,14148475504056880),(-13598483966856393,-10878787173485114),(9687242798473936,10225422953944710),(-13598483966856393,-10878787173485114),(10225422953944710,10763603109415485),(-5439393586742557,-2719696793371279),(835424216060690,2152720621883097)]),((270,8578,0,0),[(4716158501352293,9432317002704587),(123799160660497704,125567720098504814),(7074237752028440,14148475504056880),(-13598483966856393,-11010567542613556),(9687242798473936,9956332876209323),(-16318180760227671,-13598483966856393),(9956332876209323,10225422953944710),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((270,8578,1,0),[(0,9432317002704587),(123799160660497704,125567720098504814),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(9687242798473936,10711380088712438),(-16318180760227671,-13598483966856393),(9687242798473936,10225422953944710),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]),((270,8578,2,0),[(0,9432317002704587),(123799160660497704,125567720098504814),(0,7074237752028440),(-13598483966856393,-10878787173485114),(9687242798473936,10711384412168080),(-16318180760227671,-13598483966856393),(9687242798473936,10225422953944710),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]),((270,8578,3,0),[(0,9432317002704587),(123799160660497704,125567720098504814),(0,7074237752028440),(-13598483966856393,-10878787173485114),(9687242798473936,10711354147978584),(-16318180760227671,-13598483966856393),(9687242798473936,10225422953944710),(-2719696793371279,0),(4305441243766194,6380939183270725)]),((270,8585,0,0),[(0,589519812669036),(120704181643985261,121146321503487039),(1768559438007110,3537118876014220),(-16318180760227671,-15638256561884852),(9418152720738549,9687242798473936),(-12918559768513574,-12238635570170754),(10763603109415485,11301783264886259),(-5439393586742557,-4079545190056918),(3613062160509896,4305441243766194)]),((270,8585,1,0),[(0,589519812669036),(120704181643985261,121146321503487039),(1768559438007110,3537118876014220),(-16318180760227671,-15638256561884852),(9418152720738549,9687242798473936),(-13598483966856393,-12918559768513574),(10763603109415485,11301783264886259),(-5439393586742557,-4079545190056918),(3578857141196032,4305441243766194)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0270.rows batchQueries = true := by native_decide
theorem linksP270L8563S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8563S14O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8563S14O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP270L8564S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8564S1O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8564S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP270L8568S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8568S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8568S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP270L8568S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8568S1O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8568S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP270L8568S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8568S3O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8568S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP270L8568S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8568S4O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8568S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP270L8568S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8568S6O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8568S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP270L8574S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8574S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8574S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP270L8574S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8574S1O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8574S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP270L8574S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8574S4O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8574S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP270L8578S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8578S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8578S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP270L8578S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8578S1O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8578S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP270L8578S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8578S2O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8578S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP270L8578S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8578S3O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8578S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP270L8585S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8585S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8585S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP270L8585S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8585S1O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8585S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0270Block0036
