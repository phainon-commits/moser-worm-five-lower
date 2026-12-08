import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0270Block0010
import Cloud.Route.Crop.Target0270
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0270Block0010
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((270,7823,0,0),[(0,2358079250676146),(122030601222490594,123799160660497704),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(8476337448664694,8610882487532388),(-15638256561884852,-14958332363542032),(9687242798473936,10685716776595830),(-5439393586742557,-4079545190056918),(1391850074917808,2152720621883097)]),((270,7823,1,0),[(0,2358079250676146),(122030601222490594,123799160660497704),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(8476337448664694,8610882487532388),(-16318180760227671,-15638256561884852),(9687242798473936,10683379228245240),(-5439393586742557,-4079545190056918),(1391856560101271,2152720621883097)]),((270,7823,2,0),[(0,2358079250676146),(122030601222490594,123799160660497704),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(8072702332061613,8610882487532388),(-16318180760227671,-14958332363542032),(8610882487532388,10763603109415485),(-4079545190056918,-2719696793371279),(358801422024637,2152720621883097)]),((270,7823,12,0),[(0,2358079250676146),(122030601222490594,123799160660497704),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(8072702332061613,8610882487532388),(-16318180760227671,-14958332363542032),(9279948056813654,10763603109415485),(-4079545190056918,-2719696793371279),(2152720621883097,3694124792074745)]),((270,7823,15,0),[(0,2358079250676146),(122030601222490594,123799160660497704),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8072702332061613,8610882487532388),(-16318180760227671,-14958332363542032),(9289863902329214,10763603109415485),(-1359848396685640,0),(2152720621883097,3681977322871831)]),((270,7823,22,0),[(0,2358079250676146),(122030601222490594,123799160660497704),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(8072702332061613,8610882487532388),(-16318180760227671,-14958332363542032),(9293601529731961,10763603109415485),(-2719696793371279,-1359848396685640),(4305441243766194,5830370886232950)]),((270,7824,0,0),[(0,2358079250676146),(122030601222490594,123799160660497704),(0,3537118876014220),(-19037877553598949,-17678029156913310),(8476337448664694,8610882487532388),(-14958332363542032,-14278408165199213),(9687242798473936,10763603109415485),(-5439393586742557,-4079545190056918),(2769733226383245,4305441243766194)]),((270,7824,14,0),[(0,2358079250676146),(122030601222490594,123799160660497704),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(8072702332061613,8610882487532388),(-14958332363542032,-13598483966856393),(9325891258196297,10763603109415485),(-2719696793371279,-1359848396685640),(2152720621883097,3681338892588655)]),((270,7824,19,0),[(0,2358079250676146),(122030601222490594,123799160660497704),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(8072702332061613,8610882487532388),(-14958332363542032,-13598483966856393),(9339569230696576,10763603109415485),(-1359848396685640,0),(4305441243766194,5815699960086828)]),((270,7824,20,0),[(0,2358079250676146),(122030601222490594,123799160660497704),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8072702332061613,8610882487532388),(-14958332363542032,-13598483966856393),(8639342354873608,10763603109415485),(-5439393586742557,-4079545190056918),(4305441243766194,6458161865649291)]),((270,7824,21,0),[(0,2358079250676146),(122030601222490594,123799160660497704),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8072702332061613,8610882487532388),(-14958332363542032,-13598483966856393),(9378240379688911,10763603109415485),(-4079545190056918,-2719696793371279),(4305441243766194,5764846033670501)]),((270,7825,0,0),[(0,2358079250676146),(122030601222490594,123799160660497704),(3537118876014220,7074237752028440),(-17678029156913310,-16318180760227671),(8476337448664694,8610882487532388),(-16318180760227671,-14958332363542032),(8610882487532388,10763603109415485),(-5439393586742557,-4759469388399738),(1001720172733301,2152720621883097)]),((270,7825,1,0),[(0,2358079250676146),(122030601222490594,123799160660497704),(3537118876014220,7074237752028440),(-17678029156913310,-16318180760227671),(8341792409797000,8476337448664694),(-16318180760227671,-14958332363542032),(8610882487532388,10763603109415485),(-4759469388399738,-4079545190056918),(1012471165763760,2152720621883097)]),((270,7825,2,0),[(0,2358079250676146),(122030601222490594,123799160660497704),(3537118876014220,7074237752028440),(-17678029156913310,-16318180760227671),(8341792409797000,8476337448664694),(-16318180760227671,-14958332363542032),(8610882487532388,10763603109415485),(-5439393586742557,-4759469388399738),(993798881420711,2152720621883097)]),((270,7825,3,0),[(0,2358079250676146),(122030601222490594,123799160660497704),(3537118876014220,7074237752028440),(-17678029156913310,-16998104958570491),(8072702332061613,8341792409797000),(-16318180760227671,-14958332363542032),(8610882487532388,10763603109415485),(-5439393586742557,-4759469388399738),(970505543572011,2152720621883097)]),((270,7825,4,0),[(0,2358079250676146),(122030601222490594,123799160660497704),(3537118876014220,7074237752028440),(-17678029156913310,-16318180760227671),(8072702332061613,8610882487532388),(-14958332363542032,-13598483966856393),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(90783921576504,2152720621883097)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0270.rows batchQueries = true := by native_decide
theorem linksP270L7823S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7823S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7823S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP270L7823S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7823S1O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7823S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP270L7823S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7823S2O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7823S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP270L7823S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7823S12O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7823S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP270L7823S15O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7823S15O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7823S15O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP270L7823S22O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7823S22O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7823S22O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP270L7824S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7824S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7824S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP270L7824S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7824S14O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7824S14O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP270L7824S19O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7824S19O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7824S19O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP270L7824S20O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7824S20O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7824S20O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP270L7824S21O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7824S21O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7824S21O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP270L7825S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7825S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7825S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP270L7825S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7825S1O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7825S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP270L7825S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7825S2O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7825S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP270L7825S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7825S3O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7825S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP270L7825S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7825S4O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7825S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0270Block0010
