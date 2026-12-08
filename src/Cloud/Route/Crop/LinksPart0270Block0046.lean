import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0270Block0046
import Cloud.Route.Crop.Target0270
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0270Block0046
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((270,9989,10,0),[(4716158501352293,7074237752028440),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(-10878787173485114,-10198862975142295),(7534522176590839,8610882487532388),(-11218749272656524,-10878787173485114),(7534522176590839,8610882487532388),(-4079545190056918,-2719696793371279),(2152720621883097,4027396208531744)]),((270,9991,1,0),[(4716158501352293,7074237752028440),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-10198862975142295,-9518938776799475),(7534522176590839,8610882487532388),(-11558711371827934,-10878787173485114),(6593178341325977,8610882487532388),(-5439393586742557,-4079545190056918),(0,2152720621883097)]),((270,9991,5,0),[(4716158501352293,7074237752028440),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(-10198862975142295,-9518938776799475),(7534522176590839,8610882487532388),(-11558711371827934,-10878787173485114),(6899392851797675,8610882487532388),(-4079545190056918,-2719696793371279),(0,2152720621883097)]),((270,10013,4,0),[(2358079250676146,4716158501352293),(120262041784483484,123799160660497704),(10611356628042660,14148475504056880),(-10878787173485114,-9518938776799475),(7534522176590839,8610882487532388),(-13598483966856393,-12238635570170754),(8610882487532388,10763603109415485),(-5439393586742557,-4079545190056918),(42839680807428,2152720621883097)]),((270,10013,5,0),[(2358079250676146,4716158501352293),(120262041784483484,123799160660497704),(10611356628042660,14148475504056880),(-10878787173485114,-9518938776799475),(7534522176590839,8610882487532388),(-13598483966856393,-12238635570170754),(8610882487532388,10763603109415485),(-4079545190056918,-2719696793371279),(1936908127739,2152720621883097)]),((270,10013,7,0),[(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(-10878787173485114,-9518938776799475),(7534522176590839,8610882487532388),(-13598483966856393,-12238635570170754),(8610882487532388,10763603109415485),(-5439393586742557,-4079545190056918),(54935989118575,2152720621883097)]),((270,10013,8,0),[(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(-10878787173485114,-9518938776799475),(7534522176590839,8610882487532388),(-13598483966856393,-12238635570170754),(8610882487532388,10763603109415485),(-4079545190056918,-2719696793371279),(14267403619509,2152720621883097)]),((270,10062,0,0),[(0,2358079250676146),(123799160660497704,127336279536511924),(0,3537118876014220),(-10878787173485114,-10538825074313705),(8610882487532388,9612719393568032),(-12408616619756459,-12238635570170754),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(3229080932824645,4305441243766194)]),((270,10062,1,0),[(0,2358079250676146),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(-10878787173485114,-10198862975142295),(8610882487532388,9435990217854669),(-12918559768513574,-12238635570170754),(8693335110086227,9687242798473936),(-5439393586742557,-4079545190056918),(2326381585242324,4305441243766194)]),((270,10062,4,0),[(0,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-10878787173485114,-10198862975142295),(8610882487532388,9687242798473936),(-12918559768513574,-12238635570170754),(9687242798473936,10763603109415485),(-5439393586742557,-4079545190056918),(502116770806672,2152720621883097)]),((270,10062,5,0),[(0,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-10878787173485114,-10198862975142295),(8610882487532388,9687242798473936),(-12918559768513574,-12238635570170754),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(499995395238195,2152720621883097)]),((270,10062,8,0),[(0,2358079250676146),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(-10878787173485114,-10198862975142295),(8610882487532388,9687242798473936),(-12918559768513574,-12238635570170754),(9687242798473936,10763603109415485),(-5439393586742557,-4079545190056918),(2152720621883097,4249622549120654)]),((270,10064,1,0),[(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(9687242798473936,10600320601325541),(-12918559768513574,-12238635570170754),(9588632701608972,10763603109415485),(-5439393586742557,-4079545190056918),(2374012375477335,4305441243766194)]),((270,10064,5,0),[(2358079250676146,4716158501352293),(120262041784483484,123799160660497704),(10611356628042660,14148475504056880),(-10878787173485114,-9518938776799475),(8610882487532388,9381111874811324),(-12918559768513574,-12238635570170754),(9631501205454016,10763603109415485),(-5439393586742557,-4079545190056918),(1291792340988622,2152720621883097)]),((270,10064,8,0),[(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(-10878787173485114,-9518938776799475),(8610882487532388,9632025784738614),(-12918559768513574,-12238635570170754),(8857757569313852,10763603109415485),(-5439393586742557,-4079545190056918),(1032444810255133,2152720621883097)]),((270,10064,10,0),[(2358079250676146,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(9687242798473936,10763603109415485),(-12918559768513574,-12238635570170754),(9078629947710789,10763603109415485),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0270.rows batchQueries = true := by native_decide
theorem linksP270L9989S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L9989S10O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L9989S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP270L9991S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L9991S1O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L9991S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP270L9991S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L9991S5O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L9991S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP270L10013S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L10013S4O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L10013S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP270L10013S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L10013S5O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L10013S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP270L10013S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L10013S7O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L10013S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP270L10013S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L10013S8O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L10013S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP270L10062S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L10062S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L10062S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP270L10062S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L10062S1O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L10062S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP270L10062S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L10062S4O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L10062S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP270L10062S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L10062S5O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L10062S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP270L10062S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L10062S8O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L10062S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP270L10064S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L10064S1O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L10064S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP270L10064S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L10064S5O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L10064S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP270L10064S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L10064S8O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L10064S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP270L10064S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L10064S10O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L10064S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0270Block0046
