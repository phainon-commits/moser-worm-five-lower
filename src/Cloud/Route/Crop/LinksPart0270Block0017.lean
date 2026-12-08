import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0270Block0017
import Cloud.Route.Crop.Target0270
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0270Block0017
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((270,7892,7,0),[(0,2358079250676146),(125567720098504814,127336279536511924),(10611356628042660,14148475504056880),(-13598483966856393,-12238635570170754),(8072702332061613,8610882487532388),(-13598483966856393,-12238635570170754),(8610882487532388,9687242798473936),(-5439393586742557,-4079545190056918),(2152720621883097,3804898210813311)]),((270,7892,8,0),[(0,2358079250676146),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(8072702332061613,8610882487532388),(-13598483966856393,-12238635570170754),(8610882487532388,9687242798473936),(-2719696793371279,-1359848396685640),(2152720621883097,3722008919239602)]),((270,7892,12,0),[(0,2358079250676146),(125567720098504814,127336279536511924),(0,3537118876014220),(-13598483966856393,-12238635570170754),(8072702332061613,8610882487532388),(-13598483966856393,-12238635570170754),(8610882487532388,9687242798473936),(-1359848396685640,0),(4305441243766194,5857385278237769)]),((270,7899,0,0),[(1768559438007109,2358079250676146),(125567720098504814,126451999817508369),(8842797190035550,10611356628042660),(-11558711371827934,-10878787173485114),(8072702332061613,8610882487532388),(-12578597669342164,-12238635570170754),(8954260702129147,9687242798473936),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]),((270,7904,9,0),[(0,2358079250676146),(125567720098504814,127336279536511924),(10611356628042660,14148475504056880),(-13598483966856393,-12238635570170754),(8072702332061613,8610882487532388),(-12238635570170754,-10878787173485114),(8610882487532388,9687242798473936),(-4079545190056918,-2719696793371279),(2152720621883097,3855162706110408)]),((270,7904,11,0),[(0,2358079250676146),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(8072702332061613,8610882487532388),(-12238635570170754,-10878787173485114),(8610882487532388,9687242798473936),(-1359848396685640,0),(2152720621883097,3683097818459121)]),((270,7904,17,0),[(0,2358079250676146),(125567720098504814,127336279536511924),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(8072702332061613,8610882487532388),(-12238635570170754,-10878787173485114),(8610882487532388,9687242798473936),(-2719696793371279,-1359848396685640),(4305441243766194,5899197417754218)]),((270,7912,0,0),[(1179039625338073,2358079250676146),(125567720098504814,126009859958006591),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8072702332061613,8610882487532388),(-17678029156913310,-16318180760227671),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(298794019437671,2152720621883097)]),((270,7912,1,0),[(0,2358079250676146),(125567720098504814,127336279536511924),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(8072702332061613,8610882487532388),(-19037877553598949,-16318180760227671),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(526140052082976,2152720621883097)]),((270,7914,0,0),[(1179039625338073,2358079250676146),(125567720098504814,126009859958006591),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(7534522176590839,8610882487532388),(-17678029156913310,-16318180760227671),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(78235091574799,2152720621883097)]),((270,7914,1,0),[(0,2358079250676146),(125567720098504814,127336279536511924),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(7534522176590839,8610882487532388),(-19037877553598949,-16318180760227671),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(346235298200362,2152720621883097)]),((270,7915,0,0),[(1179039625338073,2358079250676146),(125567720098504814,126009859958006591),(0,3537118876014220),(-17678029156913310,-16318180760227671),(7534522176590839,8610882487532388),(-16318180760227671,-14958332363542032),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(2825520215687409,4305441243766194)]),((270,7915,17,0),[(0,2358079250676146),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(7534522176590839,8610882487532388),(-16318180760227671,-13598483966856393),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(4305441243766194,6449257708754025)]),((270,7925,1,0),[(0,2358079250676146),(123799160660497704,125567720098504814),(0,3537118876014220),(-14958332363542032,-13598483966856393),(8072702332061613,8610882487532388),(-13598483966856393,-10878787173485114),(10225422953944710,10763603109415485),(-5439393586742557,-2719696793371279),(2296066955430568,4305441243766194)]),((270,7925,3,0),[(0,2358079250676146),(123799160660497704,125567720098504814),(10611356628042660,14148475504056880),(-14958332363542032,-13598483966856393),(8072702332061613,8610882487532388),(-16318180760227671,-13598483966856393),(10225422953944710,10763603109415485),(-5439393586742557,-2719696793371279),(671524894965781,2152720621883097)]),((270,7925,7,0),[(0,2358079250676146),(123799160660497704,125567720098504814),(10611356628042660,14148475504056880),(-14958332363542032,-13598483966856393),(8072702332061613,8610882487532388),(-13598483966856393,-10878787173485114),(10225422953944710,10763603109415485),(-5439393586742557,-2719696793371279),(313641486689187,2152720621883097)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0270.rows batchQueries = true := by native_decide
theorem linksP270L7892S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7892S7O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7892S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP270L7892S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7892S8O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7892S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP270L7892S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7892S12O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7892S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP270L7899S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7899S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7899S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP270L7904S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7904S9O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7904S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP270L7904S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7904S11O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7904S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP270L7904S17O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7904S17O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7904S17O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP270L7912S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7912S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7912S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP270L7912S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7912S1O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7912S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP270L7914S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7914S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7914S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP270L7914S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7914S1O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7914S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP270L7915S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7915S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7915S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP270L7915S17O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7915S17O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7915S17O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP270L7925S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7925S1O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7925S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP270L7925S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7925S3O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7925S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP270L7925S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7925S7O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7925S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0270Block0017
