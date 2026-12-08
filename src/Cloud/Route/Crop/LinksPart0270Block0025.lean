import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0270Block0025
import Cloud.Route.Crop.Target0270
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0270Block0025
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((270,8198,8,0),[(0,1179039625338073),(120262041784483484,121146321503487039),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(9149062643003162,9687242798473936),(-14958332363542032,-13598483966856393),(9687242798473936,10763603109415485),(-5439393586742557,-4079545190056918),(559981901122889,2152720621883097)]),((270,8198,9,0),[(0,1179039625338073),(120262041784483484,121146321503487039),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(9149062643003162,9687242798473936),(-14958332363542032,-13598483966856393),(9687242798473936,10763603109415485),(-5439393586742557,-4079545190056918),(776678541945329,2152720621883097)]),((270,8198,11,0),[(0,1179039625338073),(120262041784483484,121146321503487039),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(9149062643003162,9687242798473936),(-16318180760227671,-14958332363542032),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(2152720621883097,4187498094420855)]),((270,8198,15,0),[(0,1179039625338073),(120262041784483484,121146321503487039),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(9149062643003162,9687242798473936),(-16318180760227671,-14958332363542032),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(2152720621883097,3849049339832230)]),((270,8199,3,0),[(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(9149062643003162,9687242798473936),(-16318180760227671,-14958332363542032),(9687242798473936,10225422953944710),(-5439393586742557,-4079545190056918),(272322221115958,2152720621883097)]),((270,8199,4,0),[(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(9149062643003162,9687242798473936),(-16318180760227671,-14958332363542032),(9687242798473936,10225422953944710),(-4079545190056918,-2719696793371279),(272334470906944,2152720621883097)]),((270,8199,7,0),[(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(9149062643003162,9687242798473936),(-16318180760227671,-14958332363542032),(9687242798473936,10225422953944710),(-5439393586742557,-4079545190056918),(2152720621883097,4114514560299539)]),((270,8199,8,0),[(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(9149062643003162,9687242798473936),(-16318180760227671,-14958332363542032),(9687242798473936,10225422953944710),(-4079545190056918,-2719696793371279),(2152720621883097,3372891317277722)]),((270,8199,10,0),[(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(9149062643003162,9687242798473936),(-14958332363542032,-13598483966856393),(9687242798473936,10225422953944710),(-4079545190056918,-2719696793371279),(2152720621883097,4106490947203416)]),((270,8199,11,0),[(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(9149062643003162,9687242798473936),(-16318180760227671,-14958332363542032),(9687242798473936,10225422953944710),(-5439393586742557,-4079545190056918),(2152720621883097,3774986382952227)]),((270,8199,13,0),[(0,1179039625338073),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(9149062643003162,9687242798473936),(-14958332363542032,-13598483966856393),(9687242798473936,10225422953944710),(-4079545190056918,-2719696793371279),(2152720621883097,3777975331952920)]),((270,8202,0,0),[(1179039625338073,1768559438007109),(121588461362988816,122030601222490594),(3537118876014220,7074237752028440),(-17678029156913310,-16318180760227671),(9149062643003162,9687242798473936),(-14958332363542032,-13598483966856393),(9687242798473936,10763603109415485),(-5439393586742557,-4079545190056918),(820049287220817,2152720621883097)]),((270,8202,1,0),[(1179039625338073,2358079250676146),(120262041784483484,122030601222490594),(0,3537118876014220),(-17678029156913310,-16318180760227671),(9149062643003162,9687242798473936),(-16318180760227671,-14958332363542032),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(2598468898601719,4305441243766194)]),((270,8202,7,0),[(1179039625338073,2358079250676146),(120262041784483484,122030601222490594),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(9149062643003162,9687242798473936),(-14958332363542032,-13598483966856393),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(552577983335492,2152720621883097)]),((270,8278,0,0),[(2358079250676146,2947599063345182),(123799160660497704,125567720098504814),(3537118876014220,7074237752028440),(-19037877553598949,-18357953355256130),(9149062643003162,9687242798473936),(-14958332363542032,-13598483966856393),(10763603109415485,11839963420357033),(-5439393586742557,-4079545190056918),(2283529654643909,4305441243766194)]),((270,8279,0,0),[(2358079250676146,2947599063345182),(123799160660497704,125567720098504814),(3537118876014220,7074237752028440),(-19037877553598949,-18357953355256130),(9149062643003162,9687242798473936),(-13598483966856393,-12238635570170754),(10763603109415485,11839963420357033),(-4079545190056918,-2719696793371279),(2307759020639162,4305441243766194)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0270.rows batchQueries = true := by native_decide
theorem linksP270L8198S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8198S8O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8198S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP270L8198S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8198S9O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8198S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP270L8198S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8198S11O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8198S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP270L8198S15O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8198S15O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8198S15O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP270L8199S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8199S3O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8199S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP270L8199S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8199S4O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8199S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP270L8199S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8199S7O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8199S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP270L8199S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8199S8O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8199S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP270L8199S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8199S10O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8199S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP270L8199S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8199S11O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8199S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP270L8199S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8199S13O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8199S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP270L8202S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8202S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8202S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP270L8202S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8202S1O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8202S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP270L8202S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8202S7O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8202S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP270L8278S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8278S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8278S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP270L8279S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L8279S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L8279S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0270Block0025
