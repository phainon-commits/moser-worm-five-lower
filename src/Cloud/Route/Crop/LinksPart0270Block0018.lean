import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0270Block0018
import Cloud.Route.Crop.Target0270
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0270Block0018
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((270,7930,0,0),[(1179039625338073,2358079250676146),(125567720098504814,126009859958006591),(7074237752028440,10611356628042660),(-16318180760227671,-15638256561884852),(8072702332061613,8610882487532388),(-14958332363542032,-13598483966856393),(9687242798473936,10225422953944710),(-5439393586742557,-2719696793371279),(444821616059294,2152720621883097)]),((270,7930,1,0),[(0,2358079250676146),(125567720098504814,127336279536511924),(10611356628042660,14148475504056880),(-16318180760227671,-15638256561884852),(8072702332061613,8610882487532388),(-16318180760227671,-13598483966856393),(9687242798473936,10225422953944710),(-5439393586742557,-2719696793371279),(181228451885090,2152720621883097)]),((270,7930,3,0),[(0,2358079250676146),(125567720098504814,127336279536511924),(10611356628042660,14148475504056880),(-16318180760227671,-15638256561884852),(8072702332061613,8610882487532388),(-16318180760227671,-13598483966856393),(9687242798473936,10225422953944710),(-5439393586742557,-2719696793371279),(2152720621883097,3794957145139838)]),((270,7930,4,0),[(0,2358079250676146),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(-16318180760227671,-15638256561884852),(8072702332061613,8610882487532388),(-16318180760227671,-13598483966856393),(9687242798473936,10225422953944710),(-2719696793371279,0),(2152720621883097,3705035752963968)]),((270,7932,1,0),[(1179039625338073,2358079250676146),(125567720098504814,126451999817508369),(7074237752028440,10611356628042660),(-15638256561884852,-14958332363542032),(8072702332061613,8610882487532388),(-14958332363542032,-13598483966856393),(9687242798473936,10225422953944710),(-4079545190056918,-2719696793371279),(397542466883188,2152720621883097)]),((270,7932,2,0),[(1179039625338073,2358079250676146),(125567720098504814,126451999817508369),(10611356628042660,14148475504056880),(-15638256561884852,-14958332363542032),(8072702332061613,8610882487532388),(-16318180760227671,-14958332363542032),(9687242798473936,10225422953944710),(-5439393586742557,-4079545190056918),(1092302333046499,2152720621883097)]),((270,7932,3,0),[(1179039625338073,2358079250676146),(125567720098504814,126451999817508369),(10611356628042660,14148475504056880),(-15638256561884852,-14958332363542032),(8072702332061613,8610882487532388),(-14958332363542032,-13598483966856393),(9687242798473936,10225422953944710),(-5439393586742557,-4079545190056918),(706256655292062,2152720621883097)]),((270,7932,4,0),[(1179039625338073,2358079250676146),(125567720098504814,126451999817508369),(7074237752028440,10611356628042660),(-15638256561884852,-14958332363542032),(8072702332061613,8610882487532388),(-16318180760227671,-14958332363542032),(9687242798473936,10225422953944710),(-5439393586742557,-4079545190056918),(2152720621883097,4101434665829775)]),((270,7932,5,0),[(1179039625338073,2358079250676146),(125567720098504814,126451999817508369),(7074237752028440,10611356628042660),(-15638256561884852,-14958332363542032),(8072702332061613,8610882487532388),(-16318180760227671,-14958332363542032),(9687242798473936,10225422953944710),(-4079545190056918,-2719696793371279),(2152720621883097,3346967156670696)]),((270,7932,7,0),[(1179039625338073,2358079250676146),(125567720098504814,126451999817508369),(7074237752028440,10611356628042660),(-15638256561884852,-14958332363542032),(8072702332061613,8610882487532388),(-14958332363542032,-13598483966856393),(9687242798473936,10225422953944710),(-4079545190056918,-2719696793371279),(2152720621883097,4078289766624792)]),((270,7933,1,0),[(1179039625338073,2358079250676146),(125567720098504814,126451999817508369),(7074237752028440,10611356628042660),(-15638256561884852,-14958332363542032),(8072702332061613,8610882487532388),(-13598483966856393,-12238635570170754),(9687242798473936,10225422953944710),(-4079545190056918,-2719696793371279),(399211320761107,2152720621883097)]),((270,7933,2,0),[(1179039625338073,2358079250676146),(125567720098504814,126451999817508369),(7074237752028440,10611356628042660),(-15638256561884852,-14958332363542032),(8072702332061613,8610882487532388),(-12238635570170754,-10878787173485114),(9687242798473936,10225422953944710),(-5439393586742557,-4079545190056918),(377886596381522,2152720621883097)]),((270,7933,3,0),[(1179039625338073,2358079250676146),(125567720098504814,126451999817508369),(7074237752028440,10611356628042660),(-15638256561884852,-14958332363542032),(8072702332061613,8610882487532388),(-12238635570170754,-10878787173485114),(9687242798473936,10225422953944710),(-4079545190056918,-2719696793371279),(401718204457686,2152720621883097)]),((270,7933,4,0),[(1179039625338073,2358079250676146),(125567720098504814,126451999817508369),(10611356628042660,14148475504056880),(-15638256561884852,-14958332363542032),(8072702332061613,8610882487532388),(-13598483966856393,-12238635570170754),(9687242798473936,10225422953944710),(-5439393586742557,-4079545190056918),(706366903410940,2152720621883097)]),((270,7933,5,0),[(1179039625338073,2358079250676146),(125567720098504814,126451999817508369),(10611356628042660,14148475504056880),(-15638256561884852,-14958332363542032),(8072702332061613,8610882487532388),(-12238635570170754,-10878787173485114),(9687242798473936,10225422953944710),(-5439393586742557,-4079545190056918),(706093084553596,2152720621883097)]),((270,7933,6,0),[(1179039625338073,2358079250676146),(125567720098504814,126451999817508369),(10611356628042660,14148475504056880),(-15638256561884852,-14958332363542032),(8072702332061613,8610882487532388),(-12238635570170754,-10878787173485114),(9687242798473936,10225422953944710),(-4079545190056918,-2719696793371279),(678158517072912,2152720621883097)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0270.rows batchQueries = true := by native_decide
theorem linksP270L7930S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7930S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7930S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP270L7930S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7930S1O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7930S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP270L7930S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7930S3O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7930S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP270L7930S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7930S4O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7930S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP270L7932S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7932S1O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7932S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP270L7932S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7932S2O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7932S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP270L7932S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7932S3O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7932S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP270L7932S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7932S4O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7932S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP270L7932S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7932S5O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7932S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP270L7932S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7932S7O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7932S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP270L7933S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7933S1O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7933S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP270L7933S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7933S2O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7933S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP270L7933S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7933S3O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7933S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP270L7933S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7933S4O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7933S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP270L7933S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7933S5O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7933S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP270L7933S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7933S6O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7933S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0270Block0018
