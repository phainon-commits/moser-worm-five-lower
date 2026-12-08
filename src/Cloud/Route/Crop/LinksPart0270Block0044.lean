import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0270Block0044
import Cloud.Route.Crop.Target0270
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0270Block0044
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((270,9878,1,0),[(0,1179039625338073),(119377762065479929,120262041784483484),(3537118876014220,7074237752028440),(-11558711371827934,-10878787173485114),(10225422953944710,10494513031680097),(-4759469388399738,-4079545190056918),(10763603109415485,12433385809721046),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]),((270,9878,2,0),[(0,1179039625338073),(116724922908469264,120262041784483484),(0,3537118876014220),(-11558711371827934,-10878787173485114),(10225422953944710,10763603109415485),(-4759469388399738,-4079545190056918),(10763603109415485,12087027293034878),(-2719696793371279,0),(3287388496768256,4305441243766194)]),((270,9886,0,0),[(1179039625338073,2358079250676146),(118493482346476374,120262041784483484),(7074237752028440,10611356628042660),(-11558711371827934,-10878787173485114),(10225422953944710,10494513031680097),(-4759469388399738,-4419507289228328),(11369755193342237,12634227618127320),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]),((270,9892,3,0),[(2358079250676146,4716158501352293),(120262041784483484,123799160660497704),(10611356628042660,14148475504056880),(-12238635570170754,-10878787173485114),(9687242798473936,10763603109415485),(-5439393586742557,-4079545190056918),(10763603109415485,12480489858943639),(-2719696793371279,0),(3275720931141634,4305441243766194)]),((270,9900,0,0),[(1179039625338073,2358079250676146),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-11898673470999344,-11558711371827934),(10763603109415485,11032693187150872),(-5439393586742557,-5099431487571148),(10763603109415485,12579253438483904),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]),((270,9900,1,0),[(1179039625338073,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-12238635570170754,-11558711371827934),(10763603109415485,11301783264886259),(-5439393586742557,-4759469388399738),(10763603109415485,12431917996530493),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]),((270,9900,2,0),[(1179039625338073,2358079250676146),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-12238635570170754,-11558711371827934),(10763603109415485,11301783264886259),(-5439393586742557,-4759469388399738),(10763603109415485,12636112644787352),(-2719696793371279,0),(2152720621883097,4305441243766194)]),((270,9900,3,0),[(1179039625338073,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-12238635570170754,-11558711371827934),(10763603109415485,11301783264886259),(-5439393586742557,-4759469388399738),(10763603109415485,12431891335220699),(-2719696793371279,0),(2152720621883097,4305441243766194)]),((270,9905,0,0),[(1179039625338073,2358079250676146),(118493482346476374,120262041784483484),(7074237752028440,10611356628042660),(-11558711371827934,-10878787173485114),(10763603109415485,11032693187150872),(-5439393586742557,-5099431487571148),(10763603109415485,12908387307891246),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]),((270,9909,0,0),[(2358079250676146,2947599063345182),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(-11218749272656524,-10878787173485114),(10763603109415485,11301783264886259),(-5439393586742557,-5099431487571148),(10763603109415485,12726553572216236),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]),((270,9909,1,0),[(2358079250676146,3537118876014219),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-11558711371827934,-10878787173485114),(10763603109415485,11301783264886259),(-5439393586742557,-4759469388399738),(10763603109415485,12818883849760795),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]),((270,9909,2,0),[(2358079250676146,3537118876014219),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-11558711371827934,-10878787173485114),(10763603109415485,11301783264886259),(-5439393586742557,-4759469388399738),(10763603109415485,12617195364624575),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]),((270,9909,3,0),[(2358079250676146,3537118876014219),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-11558711371827934,-10878787173485114),(10763603109415485,11301783264886259),(-5439393586742557,-4759469388399738),(10763603109415485,12818871599969809),(-2719696793371279,0),(2152720621883097,4305441243766194)]),((270,9909,4,0),[(2358079250676146,3537118876014219),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-11558711371827934,-10878787173485114),(10763603109415485,11301783264886259),(-5439393586742557,-4759469388399738),(10763603109415485,12617174467922304),(-2719696793371279,0),(2152720621883097,4305441243766194)]),((270,9911,0,0),[(3537118876014219,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-11218749272656524,-10878787173485114),(10763603109415485,11032693187150872),(-5439393586742557,-5099431487571148),(10763603109415485,12251853995365055),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]),((270,9911,1,0),[(3537118876014219,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-11558711371827934,-10878787173485114),(10763603109415485,11301783264886259),(-5439393586742557,-4759469388399738),(10763603109415485,12459789873904364),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0270.rows batchQueries = true := by native_decide
theorem linksP270L9878S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L9878S1O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L9878S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP270L9878S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L9878S2O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L9878S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP270L9886S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L9886S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L9886S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP270L9892S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L9892S3O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L9892S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP270L9900S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L9900S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L9900S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP270L9900S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L9900S1O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L9900S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP270L9900S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L9900S2O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L9900S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP270L9900S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L9900S3O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L9900S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP270L9905S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L9905S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L9905S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP270L9909S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L9909S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L9909S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP270L9909S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L9909S1O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L9909S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP270L9909S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L9909S2O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L9909S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP270L9909S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L9909S3O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L9909S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP270L9909S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L9909S4O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L9909S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP270L9911S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L9911S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L9911S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP270L9911S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L9911S1O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L9911S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0270Block0044
