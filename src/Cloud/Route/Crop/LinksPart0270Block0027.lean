import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0270Block0027
import Cloud.Route.Crop.Target0270
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0270Block0027
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((270,8327,9,0),[(0,4716158501352293),(123799160660497704,125567720098504814),(0,3537118876014220),(-19037877553598949,-16318180760227671),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-2719696793371279,0),(6458161865649291,8204652036536047)]),((270,8335,0,0),[(1179039625338073,2358079250676146),(121146321503487039,122030601222490594),(3537118876014220,7074237752028440),(-18527934404841835,-18357953355256130),(9687242798473936,10225422953944710),(-16318180760227671,-14958332363542032),(11839963420357033,12378143575827807),(-5439393586742557,-4079545190056918),(2770356524571673,4305441243766194)]),((270,8335,1,0),[(1179039625338073,2358079250676146),(120262041784483484,122030601222490594),(3537118876014220,7074237752028440),(-19037877553598949,-18357953355256130),(9687242798473936,10225422953944710),(-14958332363542032,-13598483966856393),(11839963420357033,12378143575827807),(-5439393586742557,-2719696793371279),(2540157011202466,4305441243766194)]),((270,8335,2,0),[(1179039625338073,2358079250676146),(120262041784483484,122030601222490594),(3537118876014220,7074237752028440),(-19037877553598949,-18357953355256130),(9687242798473936,10225422953944710),(-13598483966856393,-12238635570170754),(11839963420357033,12378143575827807),(-5439393586742557,-2719696793371279),(2540175746176916,4305441243766194)]),((270,8335,3,0),[(1179039625338073,2358079250676146),(120262041784483484,122030601222490594),(3537118876014220,7074237752028440),(-19037877553598949,-18357953355256130),(9687242798473936,10225422953944710),(-12238635570170754,-10878787173485114),(11839963420357033,12378143575827807),(-5439393586742557,-2719696793371279),(2540193760575425,4305441243766194)]),((270,8335,8,0),[(1179039625338073,2358079250676146),(120262041784483484,122030601222490594),(7074237752028440,10611356628042660),(-19037877553598949,-18357953355256130),(9687242798473936,10225422953944710),(-12238635570170754,-10878787173485114),(11839963420357033,12378143575827807),(-2719696793371279,0),(2152720621883097,4218862603377744)]),((270,8367,1,0),[(1179039625338073,2358079250676146),(122030601222490594,122914880941494149),(7074237752028440,10611356628042660),(-19037877553598949,-18357953355256130),(9687242798473936,10225422953944710),(-14958332363542032,-13598483966856393),(11839963420357033,12378143575827807),(-4079545190056918,-2719696793371279),(2152720621883097,4082214743772038)]),((270,8375,0,0),[(1179039625338073,1768559438007109),(122030601222490594,123799160660497704),(3537118876014220,7074237752028440),(-18357953355256130,-17678029156913310),(9956332876209323,10225422953944710),(-14958332363542032,-13598483966856393),(11839963420357033,12109053498092420),(-5439393586742557,-4079545190056918),(2791724483507680,4305441243766194)]),((270,8375,1,0),[(1179039625338073,2358079250676146),(122030601222490594,123799160660497704),(3537118876014220,7074237752028440),(-18357953355256130,-17678029156913310),(9687242798473936,10225422953944710),(-13598483966856393,-12238635570170754),(11839963420357033,12378143575827807),(-5439393586742557,-2719696793371279),(2691960023986228,4305441243766194)]),((270,8375,2,0),[(1179039625338073,2358079250676146),(122030601222490594,123799160660497704),(3537118876014220,7074237752028440),(-18357953355256130,-17678029156913310),(9687242798473936,10225422953944710),(-12238635570170754,-10878787173485114),(11839963420357033,12378143575827807),(-5439393586742557,-2719696793371279),(2691956421106527,4305441243766194)]),((270,8433,0,0),[(2358079250676146,3537118876014219),(122030601222490594,123799160660497704),(3537118876014220,7074237752028440),(-19037877553598949,-18357953355256130),(10494513031680097,10763603109415485),(-12238635570170754,-10878787173485114),(11839963420357033,12109053498092420),(-5439393586742557,-2719696793371279),(2931055047339417,4305441243766194)]),((270,8433,1,0),[(2358079250676146,3537118876014219),(122030601222490594,123799160660497704),(3537118876014220,7074237752028440),(-19037877553598949,-18357953355256130),(10494513031680097,10763603109415485),(-13598483966856393,-12238635570170754),(11839963420357033,12109053498092420),(-5439393586742557,-2719696793371279),(2738161191555527,4305441243766194)]),((270,8434,0,0),[(2358079250676146,2947599063345182),(122030601222490594,123799160660497704),(3537118876014220,7074237752028440),(-18357953355256130,-17678029156913310),(10494513031680097,10763603109415485),(-14958332363542032,-13598483966856393),(11839963420357033,12109053498092420),(-5439393586742557,-4079545190056918),(2747842849890463,4305441243766194)]),((270,8434,1,0),[(2358079250676146,3537118876014219),(122030601222490594,123799160660497704),(3537118876014220,7074237752028440),(-18357953355256130,-17678029156913310),(10225422953944710,10763603109415485),(-13598483966856393,-12238635570170754),(11839963420357033,12378143575827807),(-5439393586742557,-2719696793371279),(2646032675274274,4305441243766194)]),((270,8434,2,0),[(2358079250676146,3537118876014219),(122030601222490594,123799160660497704),(3537118876014220,7074237752028440),(-18357953355256130,-17678029156913310),(10225422953944710,10763603109415485),(-12238635570170754,-10878787173485114),(11839963420357033,12378143575827807),(-5439393586742557,-2719696793371279),(2646029072394572,4305441243766194)]),((270,8437,0,0),[(2358079250676146,3537118876014219),(122030601222490594,123799160660497704),(3537118876014220,7074237752028440),(-17678029156913310,-16318180760227671),(10494513031680097,10763603109415485),(-13598483966856393,-12238635570170754),(11839963420357033,12109053498092420),(-5439393586742557,-2719696793371279),(2635900656976601,4305441243766194)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0270.rows batchQueries = true := by native_decide
theorem linksP270L8327S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8327S9O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8327S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP270L8335S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8335S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8335S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP270L8335S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8335S1O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8335S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP270L8335S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8335S2O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8335S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP270L8335S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8335S3O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8335S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP270L8335S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8335S8O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8335S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP270L8367S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8367S1O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8367S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP270L8375S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8375S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8375S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP270L8375S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8375S1O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8375S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP270L8375S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8375S2O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8375S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP270L8433S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8433S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8433S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP270L8433S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8433S1O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8433S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP270L8434S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8434S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8434S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP270L8434S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8434S1O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8434S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP270L8434S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8434S2O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8434S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP270L8437S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8437S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8437S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0270Block0027
