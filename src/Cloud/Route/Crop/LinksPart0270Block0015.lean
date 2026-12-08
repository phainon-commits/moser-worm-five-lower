import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0270Block0015
import Cloud.Route.Crop.Target0270
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0270Block0015
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((270,7874,14,0),[(0,2358079250676146),(123799160660497704,124683440379501259),(10611356628042660,14148475504056880),(-13598483966856393,-12918559768513574),(8072702332061613,8610882487532388),(-12238635570170754,-10878787173485114),(9149062643003162,9687242798473936),(-5439393586742557,-4079545190056918),(2152720621883097,4011975162831687)]),((270,7874,15,0),[(0,2358079250676146),(123799160660497704,124683440379501259),(7074237752028440,10611356628042660),(-13598483966856393,-12918559768513574),(8072702332061613,8610882487532388),(-12238635570170754,-10878787173485114),(9149062643003162,9687242798473936),(-2719696793371279,-1359848396685640),(2152720621883097,3862738120971615)]),((270,7875,0,0),[(589519812669036,1179039625338073),(124683440379501259,125567720098504814),(0,3537118876014220),(-13598483966856393,-12918559768513574),(8072702332061613,8610882487532388),(-13598483966856393,-12918559768513574),(9418152720738549,9687242798473936),(-4079545190056918,-2719696793371279),(3570464593218434,4305441243766194)]),((270,7875,3,0),[(0,1179039625338073),(124683440379501259,125567720098504814),(7074237752028440,10611356628042660),(-13598483966856393,-12918559768513574),(8072702332061613,8610882487532388),(-13598483966856393,-12238635570170754),(9149062643003162,9687242798473936),(-5439393586742557,-4079545190056918),(378599966562498,2152720621883097)]),((270,7875,4,0),[(0,1179039625338073),(124683440379501259,125567720098504814),(10611356628042660,14148475504056880),(-13598483966856393,-12918559768513574),(8072702332061613,8610882487532388),(-13598483966856393,-12238635570170754),(9149062643003162,9687242798473936),(-5439393586742557,-4079545190056918),(512378492773613,2152720621883097)]),((270,7875,5,0),[(0,1179039625338073),(124683440379501259,125567720098504814),(10611356628042660,14148475504056880),(-13598483966856393,-12918559768513574),(8072702332061613,8610882487532388),(-13598483966856393,-12238635570170754),(9149062643003162,9687242798473936),(-4079545190056918,-2719696793371279),(481164584188263,2152720621883097)]),((270,7875,7,0),[(0,1179039625338073),(124683440379501259,125567720098504814),(7074237752028440,10611356628042660),(-13598483966856393,-12918559768513574),(8072702332061613,8610882487532388),(-13598483966856393,-12238635570170754),(9149062643003162,9687242798473936),(-4079545190056918,-2719696793371279),(2152720621883097,3859471029657936)]),((270,7876,4,0),[(1179039625338073,2358079250676146),(124683440379501259,125567720098504814),(5305678314021330,7074237752028440),(-13598483966856393,-12918559768513574),(8072702332061613,8610882487532388),(-13598483966856393,-12918559768513574),(9283607681870855,9418152720738549),(-5439393586742557,-4079545190056918),(2205845803663499,3229080932824645)]),((270,7879,0,0),[(1179039625338073,2358079250676146),(123799160660497704,125567720098504814),(0,3537118876014220),(-12918559768513574,-12238635570170754),(8072702332061613,8610882487532388),(-13598483966856393,-12238635570170754),(9418152720738549,9687242798473936),(-4079545190056918,-2719696793371279),(3099317455753323,4305441243766194)]),((270,7879,1,0),[(0,1179039625338073),(123799160660497704,125567720098504814),(0,3537118876014220),(-12918559768513574,-12238635570170754),(8072702332061613,8610882487532388),(-13598483966856393,-12238635570170754),(9418152720738549,9687242798473936),(-4079545190056918,-2719696793371279),(3182753664465781,4305441243766194)]),((270,7879,2,0),[(1179039625338073,2358079250676146),(123799160660497704,125567720098504814),(0,3537118876014220),(-12918559768513574,-12238635570170754),(8072702332061613,8610882487532388),(-13598483966856393,-12238635570170754),(9418152720738549,9687242798473936),(-5439393586742557,-4079545190056918),(3206776945742085,4305441243766194)]),((270,7879,9,0),[(0,2358079250676146),(123799160660497704,125567720098504814),(10611356628042660,14148475504056880),(-12918559768513574,-12238635570170754),(8072702332061613,8610882487532388),(-13598483966856393,-12238635570170754),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(246204946156911,2152720621883097)]),((270,7879,14,0),[(0,2358079250676146),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-12918559768513574,-12238635570170754),(8072702332061613,8610882487532388),(-12238635570170754,-10878787173485114),(8610882487532388,9687242798473936),(-2719696793371279,0),(2152720621883097,4290240694303894)]),((270,7887,0,0),[(1768559438007109,2358079250676146),(125567720098504814,127336279536511924),(0,3537118876014220),(-12238635570170754,-10878787173485114),(7803612254326226,8072702332061613),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2378041836135936,4305441243766194)]),((270,7887,2,0),[(0,2358079250676146),(125567720098504814,127336279536511924),(3537118876014220,7074237752028440),(-13598483966856393,-10878787173485114),(7534522176590839,8072702332061613),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-2719696793371279,0),(142179000524056,2152720621883097)]),((270,7887,16,0),[(0,2358079250676146),(125567720098504814,127336279536511924),(0,3537118876014220),(-13598483966856393,-10878787173485114),(7534522176590839,8072702332061613),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-2719696793371279,0),(4305441243766194,6188411380064547)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0270.rows batchQueries = true := by native_decide
theorem linksP270L7874S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7874S14O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7874S14O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP270L7874S15O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7874S15O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7874S15O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP270L7875S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7875S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7875S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP270L7875S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7875S3O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7875S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP270L7875S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7875S4O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7875S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP270L7875S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7875S5O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7875S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP270L7875S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7875S7O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7875S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP270L7876S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7876S4O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7876S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP270L7879S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7879S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7879S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP270L7879S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7879S1O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7879S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP270L7879S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7879S2O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7879S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP270L7879S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7879S9O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7879S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP270L7879S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7879S14O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7879S14O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP270L7887S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7887S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7887S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP270L7887S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7887S2O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7887S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP270L7887S16O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7887S16O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7887S16O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0270Block0015
