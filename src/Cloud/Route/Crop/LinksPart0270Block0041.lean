import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0270Block0041
import Cloud.Route.Crop.Target0270
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0270Block0041
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((270,9352,1,0),[(0,1179039625338073),(123799160660497704,124683440379501259),(7074237752028440,10611356628042660),(-12918559768513574,-12238635570170754),(9687242798473936,10225422953944710),(-14958332363542032,-13598483966856393),(11839963420357033,12378143575827807),(-4079545190056918,-2719696793371279),(2152720621883097,3725591622815167)]),((270,9358,2,0),[(0,2358079250676146),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-12918559768513574,-12238635570170754),(10225422953944710,10763603109415485),(-15475838294563398,-13598483966856393),(11839963420357033,12378143575827807),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]),((270,9358,5,0),[(0,2358079250676146),(123799160660497704,125567720098504814),(3537118876014220,7074237752028440),(-12918559768513574,-12238635570170754),(10225422953944710,10763603109415485),(-15475842618019041,-13598483966856393),(11839963420357033,12378143575827807),(-5439393586742557,-2830786184659700),(4305441243766194,5935701074317891)]),((270,9358,6,0),[(0,2358079250676146),(123799160660497704,125567720098504814),(3537118876014220,7074237752028440),(-12918559768513574,-12238635570170754),(10225422953944710,10763603109415485),(-13498268066508293,-10878787173485114),(11839963420357033,12378143575827807),(-2719696793371279,-100651488504058),(4305441243766194,5943453030284492)]),((270,9358,7,0),[(0,2358079250676146),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-12918559768513574,-12238635570170754),(10225422953944710,10763603109415485),(-13598483966856393,-10878787173485114),(11839963420357033,12378143575827807),(-5439393586742557,-2719696793371279),(4305441243766194,6223550265797143)]),((270,9364,2,0),[(0,2358079250676146),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-12238635570170754,-11558711371827934),(10225422953944710,10736916579463539),(-14959765408943461,-13598483966856393),(11839963420357033,12378143575827807),(-5439393586742557,-2719696793371279),(2152720621883097,4290600261698143)]),((270,9364,6,0),[(0,2358079250676146),(123799160660497704,125567720098504814),(3537118876014220,7074237752028440),(-12238635570170754,-11558711371827934),(10225422953944710,10763603109415485),(-13110954895674728,-10878787173485114),(11839963420357033,12378143575827807),(-2719696793371279,-486273467605552),(4305441243766194,5721560316355977)]),((270,9370,2,0),[(0,2358079250676146),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-11558711371827934,-10878787173485114),(10225422953944710,10481304514404976),(-14443067783983214,-13598483966856393),(11839963420357033,12378143575827807),(-5439393586742557,-3366857934928925),(2152720621883097,4062950866581938)]),((270,9370,4,0),[(0,2358079250676146),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-11558711371827934,-10878787173485114),(10225422953944710,10763603109415485),(-13598483966856393,-10878787173485114),(11839963420357033,12378143575827807),(-2719696793371279,0),(2152720621883097,4080139485063746)]),((270,9370,6,0),[(0,2358079250676146),(123799160660497704,125567720098504814),(3537118876014220,7074237752028440),(-11558711371827934,-10878787173485114),(10225422953944710,10763603109415485),(-12722325953174031,-10878787173485114),(11839963420357033,12378143575827807),(-2719696793371279,-871648289159497),(4305441243766194,5493649352173415)]),((270,9377,0,0),[(2358079250676146,3537118876014219),(122030601222490594,123799160660497704),(3537118876014220,7074237752028440),(-16318180760227671,-14958332363542032),(10494513031680097,10763603109415485),(-12238635570170754,-10878787173485114),(11839963420357033,12109053498092420),(-5439393586742557,-2719696793371279),(2610720130740047,4305441243766194)]),((270,9377,1,0),[(2358079250676146,3537118876014219),(122030601222490594,123799160660497704),(3537118876014220,7074237752028440),(-16318180760227671,-14958332363542032),(10494513031680097,10763603109415485),(-13598483966856393,-12238635570170754),(11839963420357033,12109053498092420),(-5439393586742557,-2719696793371279),(2610730218803213,4305441243766194)]),((270,9377,3,0),[(2358079250676146,4716158501352293),(122030601222490594,123799160660497704),(7074237752028440,10611356628042660),(-16318180760227671,-14958332363542032),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(11839963420357033,12378143575827807),(-2719696793371279,0),(2152720621883097,4034679790137098)]),((270,9377,5,0),[(2358079250676146,4716158501352293),(122030601222490594,123799160660497704),(7074237752028440,10611356628042660),(-16318180760227671,-14958332363542032),(10225422953944710,10763603109415485),(-15347577938903708,-13598483966856393),(11839963420357033,12378143575827807),(-5439393586742557,-3252945687394066),(4305441243766194,5569590129954047)]),((270,9378,0,0),[(2358079250676146,3537118876014219),(122030601222490594,123799160660497704),(3537118876014220,7074237752028440),(-14958332363542032,-13598483966856393),(10494513031680097,10763603109415485),(-12238635570170754,-10878787173485114),(11839963420357033,12109053498092420),(-5439393586742557,-2719696793371279),(2584744088665315,4305441243766194)]),((270,9378,1,0),[(2358079250676146,3537118876014219),(122030601222490594,123799160660497704),(3537118876014220,7074237752028440),(-14958332363542032,-13598483966856393),(10494513031680097,10763603109415485),(-13598483966856393,-12238635570170754),(11839963420357033,12109053498092420),(-5439393586742557,-2719696793371279),(2584753456152540,4305441243766194)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0270.rows batchQueries = true := by native_decide
theorem linksP270L9352S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L9352S1O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L9352S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP270L9358S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L9358S2O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L9358S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP270L9358S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L9358S5O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L9358S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP270L9358S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L9358S6O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L9358S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP270L9358S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L9358S7O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L9358S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP270L9364S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L9364S2O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L9364S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP270L9364S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L9364S6O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L9364S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP270L9370S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L9370S2O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L9370S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP270L9370S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L9370S4O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L9370S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP270L9370S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L9370S6O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L9370S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP270L9377S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L9377S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L9377S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP270L9377S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L9377S1O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L9377S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP270L9377S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L9377S3O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L9377S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP270L9377S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L9377S5O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L9377S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP270L9378S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L9378S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L9378S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP270L9378S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L9378S1O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L9378S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0270Block0041
