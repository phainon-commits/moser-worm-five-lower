import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0270Block0016
import Cloud.Route.Crop.Target0270
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0270Block0016
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((270,7888,0,0),[(1179039625338073,2358079250676146),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(-16318180760227671,-14958332363542032),(8072702332061613,8610882487532388),(-14958332363542032,-13598483966856393),(9418152720738549,9687242798473936),(-5439393586742557,-2719696793371279),(297661274059395,2152720621883097)]),((270,7888,3,0),[(0,2358079250676146),(125567720098504814,127336279536511924),(10611356628042660,14148475504056880),(-16318180760227671,-14958332363542032),(8072702332061613,8610882487532388),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,3711665051615457)]),((270,7888,4,0),[(0,2358079250676146),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(-16318180760227671,-14958332363542032),(8072702332061613,8610882487532388),(-16228277382450309,-13598483966856393),(8630472785623479,9687242798473936),(-2719696793371279,-51291316012137),(2152720621883097,3606718209930798)]),((270,7889,0,0),[(1179039625338073,2358079250676146),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(-14958332363542032,-13598483966856393),(8072702332061613,8610882487532388),(-14958332363542032,-13598483966856393),(9418152720738549,9687242798473936),(-5439393586742557,-4079545190056918),(588923113192283,2152720621883097)]),((270,7889,1,0),[(0,2358079250676146),(125567720098504814,127336279536511924),(10611356628042660,14148475504056880),(-14958332363542032,-13598483966856393),(8072702332061613,8610882487532388),(-16318180760227671,-14958332363542032),(8942330126284287,9687242798473936),(-5439393586742557,-3061470645636782),(851648703934270,2152720621883097)]),((270,7889,2,0),[(0,2358079250676146),(125567720098504814,127336279536511924),(10611356628042660,14148475504056880),(-14958332363542032,-13598483966856393),(8072702332061613,8610882487532388),(-14958332363542032,-13598483966856393),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(165392354443375,2152720621883097)]),((270,7889,3,0),[(0,2358079250676146),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(-14958332363542032,-13598483966856393),(8072702332061613,8610882487532388),(-16318180760227671,-14958332363542032),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4057433416606454)]),((270,7889,7,0),[(0,2358079250676146),(125567720098504814,127336279536511924),(0,3537118876014220),(-14958332363542032,-13598483966856393),(8072702332061613,8610882487532388),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-2719696793371279,-1359848396685640),(4305441243766194,6282511392118677)]),((270,7890,0,0),[(0,2358079250676146),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(-14278408165199213,-13598483966856393),(8072702332061613,8610882487532388),(-13598483966856393,-12238635570170754),(9418152720738549,9687242798473936),(-5439393586742557,-4079545190056918),(237773487078533,2152720621883097)]),((270,7890,3,0),[(0,2358079250676146),(125567720098504814,127336279536511924),(10611356628042660,14148475504056880),(-14958332363542032,-13598483966856393),(8072702332061613,8610882487532388),(-13598483966856393,-12238635570170754),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4138598369954836)]),((270,7890,5,0),[(0,2358079250676146),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(-14958332363542032,-13598483966856393),(8072702332061613,8610882487532388),(-13598483966856393,-12238635570170754),(8610882487532388,9687242798473936),(-2719696793371279,0),(2152720621883097,4003721686010583)]),((270,7891,0,0),[(1179039625338073,2358079250676146),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(-13598483966856393,-12918559768513574),(8072702332061613,8610882487532388),(-14278408165199213,-13598483966856393),(8628584156083745,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4242724475643403)]),((270,7891,2,0),[(0,2358079250676146),(125567720098504814,127336279536511924),(0,3537118876014220),(-13598483966856393,-12238635570170754),(8072702332061613,8610882487532388),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-2719696793371279,0),(4305441243766194,5929602840134462)]),((270,7892,2,0),[(0,2358079250676146),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(8072702332061613,8610882487532388),(-13598483966856393,-12238635570170754),(8610882487532388,9687242798473936),(-5439393586742557,-4079545190056918),(29960106449089,2152720621883097)]),((270,7892,3,0),[(0,2358079250676146),(125567720098504814,127336279536511924),(10611356628042660,14148475504056880),(-13598483966856393,-12238635570170754),(8072702332061613,8610882487532388),(-13598483966856393,-12238635570170754),(8610882487532388,9687242798473936),(-5439393586742557,-4079545190056918),(74955029894193,2152720621883097)]),((270,7892,4,0),[(0,2358079250676146),(125567720098504814,127336279536511924),(10611356628042660,14148475504056880),(-13598483966856393,-12238635570170754),(8072702332061613,8610882487532388),(-13598483966856393,-12238635570170754),(8610882487532388,9687242798473936),(-4079545190056918,-2719696793371279),(35211663902573,2152720621883097)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0270.rows batchQueries = true := by native_decide
theorem linksP270L7888S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7888S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7888S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP270L7888S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7888S3O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7888S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP270L7888S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7888S4O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7888S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP270L7889S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7889S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7889S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP270L7889S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7889S1O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7889S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP270L7889S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7889S2O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7889S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP270L7889S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7889S3O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7889S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP270L7889S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7889S7O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7889S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP270L7890S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7890S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7890S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP270L7890S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7890S3O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7890S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP270L7890S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7890S5O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7890S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP270L7891S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7891S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7891S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP270L7891S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7891S2O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7891S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP270L7892S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7892S2O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7892S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP270L7892S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7892S3O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7892S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP270L7892S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7892S4O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7892S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0270Block0016
