import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0270Block0042
import Cloud.Route.Crop.Target0270
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0270Block0042
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((270,9378,3,0),[(2358079250676146,4716158501352293),(122030601222490594,123799160660497704),(7074237752028440,10611356628042660),(-14958332363542032,-13598483966856393),(10225422953944710,10763603109415485),(-16039524676595778,-13598483966856393),(11839963420357033,12378143575827807),(-2719696793371279,-278525659386683),(2152720621883097,3598393396091596)]),((270,9379,0,0),[(2358079250676146,2947599063345182),(122030601222490594,123799160660497704),(3537118876014220,7074237752028440),(-13598483966856393,-12918559768513574),(10494513031680097,10763603109415485),(-13598483966856393,-12238635570170754),(11839963420357033,12109053498092420),(-5439393586742557,-4079545190056918),(2663102398725919,4305441243766194)]),((270,9379,1,0),[(2358079250676146,3537118876014219),(122030601222490594,123799160660497704),(3537118876014220,7074237752028440),(-13598483966856393,-12918559768513574),(10225422953944710,10763603109415485),(-12238635570170754,-10878787173485114),(11839963420357033,12378143575827807),(-5439393586742557,-2719696793371279),(2554780379336523,4305441243766194)]),((270,9383,0,0),[(2358079250676146,3537118876014219),(122030601222490594,123799160660497704),(3537118876014220,7074237752028440),(-12918559768513574,-12238635570170754),(10494513031680097,10763603109415485),(-12238635570170754,-10878787173485114),(11839963420357033,12109053498092420),(-5439393586742557,-2719696793371279),(2627461992138819,4305441243766194)]),((270,9383,1,0),[(2358079250676146,3537118876014219),(122030601222490594,123799160660497704),(3537118876014220,7074237752028440),(-12918559768513574,-12238635570170754),(10494513031680097,10763603109415485),(-13598483966856393,-12238635570170754),(11839963420357033,12109053498092420),(-5439393586742557,-2719696793371279),(2639922911875798,4305441243766194)]),((270,9383,3,0),[(2358079250676146,4716158501352293),(122030601222490594,123799160660497704),(3537118876014220,7074237752028440),(-12918559768513574,-12238635570170754),(10225422953944710,10763603109415485),(-13262190815193412,-10878787173485114),(11839963420357033,12378143575827807),(-2719696793371279,-116629539406028),(4305441243766194,5910292125508237)]),((270,9384,0,0),[(2358079250676146,3537118876014219),(122030601222490594,123799160660497704),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(10494513031680097,10763603109415485),(-12238635570170754,-10878787173485114),(11839963420357033,12109053498092420),(-5439393586742557,-2719696793371279),(2527323553704311,4305441243766194)]),((270,9384,1,0),[(2358079250676146,3537118876014219),(122030601222490594,123799160660497704),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(10494513031680097,10763603109415485),(-13598483966856393,-12238635570170754),(11839963420357033,12109053498092420),(-5439393586742557,-2719696793371279),(2788824165347653,4305441243766194)]),((270,9384,4,0),[(2358079250676146,4716158501352293),(122030601222490594,123799160660497704),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(10225422953944710,10763603109415485),(-13263454705392837,-10878787173485114),(11839963420357033,12378143575827807),(-2719696793371279,-334719053521221),(4305441243766194,5795897092093325)]),((270,9397,3,0),[(0,9432317002704587),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(10763603109415485,12286721223968128),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-2719696793371279,0),(4305441243766194,7122623675247475)]),((270,9397,4,0),[(0,9432317002704587),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,8154074090704885)]),((270,9397,5,0),[(0,9432317002704587),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(10763603109415485,12053067990116683),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-2719696793371279,0),(4305441243766194,6432371011591237)]),((270,9497,4,0),[(0,4716158501352293),(120262041784483484,123799160660497704),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(7534522176590839,8610882487532388),(-9518938776799475,-8159090380113836),(9687242798473936,10763603109415485),(-5439393586742557,-4079545190056918),(240294061717980,2152720621883097)]),((270,9497,5,0),[(0,4716158501352293),(120262041784483484,123799160660497704),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(7534522176590839,8610882487532388),(-9518938776799475,-8159090380113836),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(203312663305834,2152720621883097)]),((270,9797,0,0),[(0,2358079250676146),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(6996342021120065,7534522176590839),(-5439393586742557,-4759469388399738),(8610882487532388,10321317920666327),(-5439393586742557,-2719696793371279),(735172647203542,2152720621883097)]),((270,9797,1,0),[(0,2358079250676146),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(-13598483966856393,-10878787173485114),(6458161865649291,7534522176590839),(-5439393586742557,-2719696793371279),(8610882487532388,10763603109415485),(-2719696793371279,0),(396773612354804,2152720621883097)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0270.rows batchQueries = true := by native_decide
theorem linksP270L9378S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L9378S3O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L9378S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP270L9379S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L9379S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L9379S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP270L9379S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L9379S1O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L9379S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP270L9383S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L9383S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L9383S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP270L9383S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L9383S1O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L9383S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP270L9383S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L9383S3O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L9383S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP270L9384S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L9384S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L9384S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP270L9384S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L9384S1O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L9384S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP270L9384S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L9384S4O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L9384S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP270L9397S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L9397S3O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L9397S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP270L9397S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L9397S4O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L9397S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP270L9397S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L9397S5O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L9397S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP270L9497S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L9497S4O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L9497S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP270L9497S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L9497S5O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L9497S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP270L9797S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L9797S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L9797S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP270L9797S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L9797S1O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L9797S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0270Block0042
