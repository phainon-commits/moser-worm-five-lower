import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0366Block0004
import Cloud.Route.Crop.Target0366
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0366Block0004
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((366,5706,2,0),[(4716158501352293,9432317002704587),(113187804032455044,120262041784483484),(10611356628042660,14148475504056880),(12238635570170752,13598483966856391),(8610882487532388,12835128513760705),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-4079545190056918,-2719696793371279),(4305441243766194,6458161865649291)]),((366,5706,3,0),[(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(12238635570170752,13598483966856391),(8610882487532388,12835128513760705),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-4079545190056918,-2719696793371279),(4305441243766194,6458161865649291)]),((366,5706,4,0),[(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(12238635570170752,13598483966856391),(8610882487532388,12835128513760705),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-4079545190056918,-2719696793371279),(4305441243766194,6458161865649291)]),((366,5706,5,0),[(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(10611356628042660,14148475504056880),(12238635570170752,13598483966856391),(8610882487532388,11560773389953321),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-4079545190056918,-2719696793371279),(4305441243766194,6458161865649291)]),((366,5706,6,0),[(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(12238635570170752,13598483966856391),(8610882487532388,12835128513760705),(5439393586742556,10878787173485113),(12916323731298582,17218314857462241),(-4079545190056918,-2719696793371279),(4305441243766194,6458161865649291)]),((366,5706,7,0),[(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(10611356628042660,14148475504056880),(12238635570170752,13598483966856391),(8610882487532388,12835128513760705),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(-4079545190056918,-2719696793371279),(4305441243766194,6458161865649291)]),((366,5840,5,0),[(7074237752028440,9432317002704587),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(10878787173485113,13598483966856391),(8610882487532388,12112172511050353),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(-2719696793371279,0),(4305441243766194,5381801554707742)]),((366,5840,6,0),[(7074237752028440,9432317002704587),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(8610882487532388,11825220436616874),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(-2719696793371279,0),(4305441243766194,5381801554707742)]),((366,5840,7,0),[(7074237752028440,9432317002704587),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(10878787173485113,13598483966856391),(8610882487532388,12112172511050353),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(-2719696793371279,0),(4305441243766194,5381801554707742)]),((366,5840,8,0),[(7074237752028440,9432317002704587),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(8610882487532388,11825220436616874),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(-2719696793371279,0),(4305441243766194,5381801554707742)]),((366,5840,9,0),[(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(10878787173485113,13598483966856391),(8610882487532388,12916323731298582),(5439393586742556,8159090380113834),(12916323731298582,17118256402957115),(-2719696793371279,0),(4305441243766194,5381801554707742)]),((366,6083,0,0),[(4716158501352293,7074237752028440),(113187804032455044,120262041784483484),(12379916066049770,14148475504056880),(16318180760227669,19037877553598947),(10763603109415485,12904246157961886),(8159090380113834,10878787173485113),(10763603109415485,12916323731298582),(-2719696793371279,0),(5381801554707742,5650891632443129)]),((366,6083,5,0),[(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(16318180760227669,19037877553598947),(10763603109415485,12916323731298582),(8159090380113834,10878787173485113),(8859883268337971,12916323731298582),(-2719696793371279,0),(5381801554707742,6458161865649291)]),((366,6083,7,0),[(4716158501352293,7074237752028440),(134410517288540364,141484755040568805),(10611356628042660,14148475504056880),(16318180760227669,19037877553598947),(10763603109415485,11555554978993094),(8159090380113834,10878787173485113),(10232121427886476,12916323731298582),(-2719696793371279,0),(5381801554707742,6458161865649291)]),((366,6215,0,0),[(1179039625338073,2358079250676146),(127336279536511924,134410517288540364),(14148475504056880,17685594380071100),(13598483966856391,16318180760227669),(6458161865649291,8610882487532388),(5439393586742556,8159090380113834),(8610882487532388,11659263150636242),(-3399620991714099,-2719696793371279),(1076360310941548,2152720621883097)]),((366,6215,1,0),[(0,2358079250676146),(127336279536511924,134410517288540364),(14148475504056880,17685594380071100),(13598483966856391,16318180760227669),(4888670365877600,8610882487532388),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(1076360310941548,2152720621883097)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0366.rows batchQueries = true := by native_decide
theorem linksP366L5706S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L5706S2O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L5706S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP366L5706S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L5706S3O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L5706S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP366L5706S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L5706S4O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L5706S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP366L5706S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L5706S5O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L5706S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP366L5706S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L5706S6O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L5706S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP366L5706S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L5706S7O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L5706S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP366L5840S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L5840S5O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L5840S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP366L5840S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L5840S6O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L5840S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP366L5840S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L5840S7O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L5840S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP366L5840S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L5840S8O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L5840S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP366L5840S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L5840S9O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L5840S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP366L6083S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L6083S0O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L6083S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP366L6083S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L6083S5O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L6083S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP366L6083S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L6083S7O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L6083S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP366L6215S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L6215S0O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L6215S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP366L6215S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L6215S1O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L6215S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0366Block0004
