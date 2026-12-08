import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0270Block0014
import Cloud.Route.Crop.Target0270
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0270Block0014
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((270,7867,4,0),[(0,2358079250676146),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-14958332363542032,-14278408165199213),(8072702332061613,8610882487532388),(-13598483966856393,-12238635570170754),(8610882487532388,9687242798473936),(-2719696793371279,0),(2152720621883097,3999351392932182)]),((270,7868,0,0),[(0,2358079250676146),(123799160660497704,125567720098504814),(0,3537118876014220),(-14278408165199213,-13598483966856393),(8072702332061613,8610882487532388),(-12918559768513574,-12238635570170754),(9418152720738549,9687242798473936),(-4079545190056918,-2719696793371279),(2901550344884647,4305441243766194)]),((270,7868,1,0),[(0,2358079250676146),(123799160660497704,125567720098504814),(0,3537118876014220),(-14278408165199213,-13598483966856393),(8072702332061613,8610882487532388),(-13598483966856393,-12918559768513574),(9418152720738549,9687242798473936),(-4079545190056918,-2719696793371279),(2950789460618585,4305441243766194)]),((270,7868,2,0),[(0,2358079250676146),(123799160660497704,125567720098504814),(0,3537118876014220),(-14278408165199213,-13598483966856393),(8072702332061613,8610882487532388),(-13598483966856393,-12918559768513574),(9418152720738549,9687242798473936),(-5439393586742557,-4079545190056918),(2995648195210956,4305441243766194)]),((270,7868,6,0),[(0,2358079250676146),(123799160660497704,125567720098504814),(10611356628042660,14148475504056880),(-14278408165199213,-13598483966856393),(8072702332061613,8610882487532388),(-13598483966856393,-12238635570170754),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4013829204726283)]),((270,7868,7,0),[(0,2358079250676146),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-14278408165199213,-13598483966856393),(8072702332061613,8610882487532388),(-13598483966856393,-12238635570170754),(8610882487532388,9687242798473936),(-2719696793371279,0),(2152720621883097,3857432520322603)]),((270,7870,4,0),[(0,2358079250676146),(123799160660497704,125567720098504814),(10611356628042660,14148475504056880),(-13598483966856393,-12238635570170754),(7534522176590839,8610882487532388),(-14958332363542032,-13598483966856393),(8610882487532388,9687242798473936),(-5439393586742557,-4079545190056918),(162254966798963,2152720621883097)]),((270,7872,2,0),[(1768559438007109,2358079250676146),(123799160660497704,125567720098504814),(0,3537118876014220),(-13598483966856393,-12238635570170754),(7803612254326226,8072702332061613),(-13598483966856393,-12238635570170754),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2554351636651997,4305441243766194)]),((270,7872,3,0),[(1179039625338073,1768559438007109),(123799160660497704,125567720098504814),(0,3537118876014220),(-13598483966856393,-12238635570170754),(7803612254326226,8072702332061613),(-13598483966856393,-12238635570170754),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2495279541635644,4305441243766194)]),((270,7872,7,0),[(0,2358079250676146),(123799160660497704,125567720098504814),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(7534522176590839,8072702332061613),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-2719696793371279,0),(440866374722552,2152720621883097)]),((270,7872,30,0),[(0,2358079250676146),(123799160660497704,125567720098504814),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(7534522176590839,8072702332061613),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-2719696793371279,0),(4305441243766194,6208986705466137)]),((270,7874,3,0),[(0,2358079250676146),(123799160660497704,124683440379501259),(0,3537118876014220),(-13598483966856393,-12918559768513574),(8072702332061613,8610882487532388),(-12238635570170754,-10878787173485114),(9149062643003162,9687242798473936),(-4079545190056918,-2719696793371279),(2343865639859687,4305441243766194)]),((270,7874,6,0),[(0,2358079250676146),(123799160660497704,124683440379501259),(7074237752028440,10611356628042660),(-13598483966856393,-12918559768513574),(8072702332061613,8610882487532388),(-13598483966856393,-12238635570170754),(9149062643003162,9687242798473936),(-5439393586742557,-4079545190056918),(58555442067100,2152720621883097)]),((270,7874,7,0),[(0,2358079250676146),(123799160660497704,124683440379501259),(7074237752028440,10611356628042660),(-13598483966856393,-12918559768513574),(8072702332061613,8610882487532388),(-13598483966856393,-12238635570170754),(9149062643003162,9687242798473936),(-4079545190056918,-2719696793371279),(70140862036519,2152720621883097)]),((270,7874,9,0),[(0,2358079250676146),(123799160660497704,124683440379501259),(10611356628042660,14148475504056880),(-13598483966856393,-12918559768513574),(8072702332061613,8610882487532388),(-13598483966856393,-12238635570170754),(9149062643003162,9687242798473936),(-5439393586742557,-4079545190056918),(361930883333704,2152720621883097)]),((270,7874,11,0),[(0,2358079250676146),(123799160660497704,124683440379501259),(7074237752028440,10611356628042660),(-13598483966856393,-12918559768513574),(8072702332061613,8610882487532388),(-13598483966856393,-12238635570170754),(9149062643003162,9687242798473936),(-4079545190056918,-2719696793371279),(2152720621883097,3930331026482953)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0270.rows batchQueries = true := by native_decide
theorem linksP270L7867S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7867S4O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7867S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP270L7868S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7868S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7868S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP270L7868S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7868S1O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7868S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP270L7868S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7868S2O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7868S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP270L7868S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7868S6O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7868S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP270L7868S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7868S7O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7868S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP270L7870S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7870S4O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7870S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP270L7872S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7872S2O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7872S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP270L7872S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7872S3O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7872S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP270L7872S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7872S7O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7872S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP270L7872S30O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7872S30O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7872S30O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP270L7874S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7874S3O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7874S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP270L7874S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7874S6O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7874S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP270L7874S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7874S7O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7874S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP270L7874S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7874S9O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7874S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP270L7874S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L7874S11O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L7874S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0270Block0014
