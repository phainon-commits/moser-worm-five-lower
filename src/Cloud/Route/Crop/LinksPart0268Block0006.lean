import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0268Block0006
import Cloud.Route.Crop.Target0268
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0268Block0006
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((268,2852,4,0),[(16506554754733027,18864634005409174),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(3364000130749381,4305441243766194),(-10878787173485114,-6969963897670601),(4305441243766194,5984451639564252),(-10878787173485114,-5439393586742557),(-3219954117963802,0)]),((268,2865,0,0),[(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(4305441243766194,5381801554707742),(-10878787173485114,-8159090380113836),(2740066394341889,4305441243766194),(-10878787173485114,-5439393586742557),(-3765304004041350,0)]),((268,2865,6,0),[(16506554754733027,18864634005409174),(127336279536511924,134410517288540364),(14148475504056880,21222713256085320),(-16318180760227671,-13598483966856393),(4463063627844459,8610882487532388),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]),((268,2865,8,0),[(16506554754733027,18864634005409174),(127336279536511924,134410517288540364),(21222713256085320,28296951008113761),(-16318180760227671,-13598483966856393),(4523772871397354,7005541614150888),(-10878787173485114,-6233277320416321),(4305441243766194,6465344566622992),(-10878787173485114,-5439393586742557),(-1681270842523027,0)]),((268,2865,9,0),[(16506554754733027,18864634005409174),(127336279536511924,134410517288540364),(21222713256085320,28296951008113761),(-13598483966856393,-10878787173485114),(4305441243766194,7737455096376095),(-10878787173485114,-5439393586742557),(4305441243766194,7576774588006860),(-10878787173485114,-5439393586742557),(-2429206330782567,0)]),((268,2881,0,0),[(16506554754733027,17685594380071100),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(3229080932824645,4305441243766194),(-10878787173485114,-8159090380113836),(2288898665975675,4305441243766194),(-5439393586742557,-2719696793371279),(-3263555447540212,0)]),((268,2881,1,0),[(16506554754733027,17685594380071100),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(2152720621883097,3229080932824645),(-10878787173485114,-8159090380113836),(1220835786987594,4305441243766194),(-5439393586742557,-2719696793371279),(-4033496604442995,0)]),((268,2881,2,0),[(16506554754733027,17685594380071100),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(1076360310941548,2152720621883097),(-10878787173485114,-8159090380113836),(177392826154451,4305441243766194),(-5439393586742557,-2719696793371279),(-4298185764622516,0)]),((268,2881,3,0),[(16506554754733027,17685594380071100),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(0,1076360310941548),(-10878787173485114,-8159090380113836),(0,3925402287050759),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]),((268,2946,0,0),[(11790396253380733,12379916066049769),(134410517288540364,137947636164554584),(10611356628042660,14148475504056880),(-10878787173485114,-9518938776799475),(2152720621883097,4305441243766194),(-10878787173485114,-8159090380113836),(2662053240156727,4305441243766194),(-5439393586742557,-5099431487571148),(-538180155470775,0)]),((268,2946,1,0),[(11790396253380733,14148475504056880),(137947636164554584,141484755040568805),(10611356628042660,14148475504056880),(-10878787173485114,-8159090380113836),(2152720621883097,4305441243766194),(-10878787173485114,-8159090380113836),(2635077038676748,4305441243766194),(-5439393586742557,-4759469388399738),(-538180155470775,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0268.rows batchQueries = true := by native_decide
theorem linksP268L2852S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P268L2852S3O0.localLedger k = some b → Target0268.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P268L2852S3O0.localLedger at h
  simp at h
theorem linksP268L2852S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P268L2852S4O0.localLedger k = some b → Target0268.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P268L2852S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP268L2852S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P268L2852S5O0.localLedger k = some b → Target0268.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P268L2852S5O0.localLedger at h
  simp at h
theorem linksP268L2865S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P268L2865S0O0.localLedger k = some b → Target0268.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P268L2865S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP268L2865S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P268L2865S1O0.localLedger k = some b → Target0268.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P268L2865S1O0.localLedger at h
  simp at h
theorem linksP268L2865S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P268L2865S2O0.localLedger k = some b → Target0268.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P268L2865S2O0.localLedger at h
  simp at h
theorem linksP268L2865S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P268L2865S6O0.localLedger k = some b → Target0268.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P268L2865S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP268L2865S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P268L2865S8O0.localLedger k = some b → Target0268.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P268L2865S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP268L2865S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P268L2865S9O0.localLedger k = some b → Target0268.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P268L2865S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP268L2865S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P268L2865S10O0.localLedger k = some b → Target0268.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P268L2865S10O0.localLedger at h
  simp at h
theorem linksP268L2881S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P268L2881S0O0.localLedger k = some b → Target0268.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P268L2881S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP268L2881S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P268L2881S1O0.localLedger k = some b → Target0268.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P268L2881S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP268L2881S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P268L2881S2O0.localLedger k = some b → Target0268.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P268L2881S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP268L2881S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P268L2881S3O0.localLedger k = some b → Target0268.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P268L2881S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP268L2946S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P268L2946S0O0.localLedger k = some b → Target0268.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P268L2946S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP268L2946S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P268L2946S1O0.localLedger k = some b → Target0268.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P268L2946S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0268Block0006
