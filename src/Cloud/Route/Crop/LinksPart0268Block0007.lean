import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0268Block0007
import Cloud.Route.Crop.Target0268
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0268Block0007
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((268,3042,0,0),[(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(14148475504056880,21222713256085320),(-10878787173485114,-8159090380113836),(3229080932824645,4305441243766194),(-10878787173485114,-8159090380113836),(1638893050893380,4305441243766194),(-5439393586742557,0),(-4305441243766195,0)]),((268,3042,1,0),[(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(14148475504056880,21222713256085320),(-10878787173485114,-8159090380113836),(2152720621883097,3229080932824645),(-10878787173485114,-8159090380113836),(994946038317795,4305441243766194),(-5439393586742557,0),(-4305441243766195,0)]),((268,3042,2,0),[(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(14148475504056880,21222713256085320),(-10878787173485114,-8159090380113836),(1076360310941548,2152720621883097),(-10878787173485114,-8159090380113836),(349961396388064,4305441243766194),(-5439393586742557,0),(-4305441243766195,0)]),((268,3042,8,0),[(16506554754733027,18864634005409174),(134410517288540364,141484755040568805),(14148475504056880,21222713256085320),(-10878787173485114,-8159090380113836),(4305441243766194,6132994046217798),(-10878787173485114,-5492585061509474),(3146779631218285,4305441243766194),(-5439393586742557,0),(-4305441243766195,0)]),((268,3042,9,0),[(16506554754733027,18864634005409174),(134410517288540364,141484755040568805),(14148475504056880,21222713256085320),(-8159090380113836,-5439393586742557),(4305441243766194,6136861377289813),(-10878787173485114,-5439393586742557),(3146780351794226,4305441243766194),(-5439393586742557,0),(-4305441243766195,0)]),((268,3042,13,0),[(16506554754733027,18864634005409174),(127336279536511924,134410517288540364),(14148475504056880,21222713256085320),(-10878787173485114,-8159090380113836),(5627688006299006,8610882487532388),(-5439393586742557,0),(4830792265194455,8610882487532388),(-5439393586742557,0),(-3348816875109650,0)]),((268,3161,2,0),[(16506554754733027,18864634005409174),(141484755040568805,145021873916583025),(7074237752028440,14148475504056880),(-8159090380113836,-5439393586742557),(0,2152720621883097),(-10878787173485114,-5439393586742557),(732214682968285,2152720621883097),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]),((268,3161,3,0),[(16506554754733027,18864634005409174),(141484755040568805,145021873916583025),(7074237752028440,14148475504056880),(-5439393586742557,-2719696793371279),(0,2152720621883097),(-10878787173485114,-5439393586742557),(730331097460134,2152720621883097),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]),((268,3161,4,0),[(16506554754733027,18864634005409174),(141484755040568805,145021873916583025),(7074237752028440,14148475504056880),(-2719696793371279,0),(0,2152720621883097),(-10878787173485114,-5439393586742557),(730331097460134,2152720621883097),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]),((268,3161,5,0),[(16506554754733027,18864634005409174),(141484755040568805,145021873916583025),(7074237752028440,14148475504056880),(-2719696793371279,0),(206050131303335,2145985398568372),(-5439393586742557,-892838986414171),(1447691107417500,2152720621883097),(-10878787173485114,-5439393586742557),(-4305441243766195,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0268.rows batchQueries = true := by native_decide
theorem linksP268L3042S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P268L3042S0O0.localLedger k = some b → Target0268.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P268L3042S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP268L3042S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P268L3042S1O0.localLedger k = some b → Target0268.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P268L3042S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP268L3042S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P268L3042S2O0.localLedger k = some b → Target0268.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P268L3042S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP268L3042S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P268L3042S8O0.localLedger k = some b → Target0268.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P268L3042S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP268L3042S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P268L3042S9O0.localLedger k = some b → Target0268.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P268L3042S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP268L3042S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P268L3042S13O0.localLedger k = some b → Target0268.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P268L3042S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP268L3161S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P268L3161S0O0.localLedger k = some b → Target0268.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P268L3161S0O0.localLedger at h
  simp at h
theorem linksP268L3161S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P268L3161S1O0.localLedger k = some b → Target0268.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P268L3161S1O0.localLedger at h
  simp at h
theorem linksP268L3161S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P268L3161S2O0.localLedger k = some b → Target0268.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P268L3161S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP268L3161S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P268L3161S3O0.localLedger k = some b → Target0268.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P268L3161S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP268L3161S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P268L3161S4O0.localLedger k = some b → Target0268.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P268L3161S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP268L3161S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P268L3161S5O0.localLedger k = some b → Target0268.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P268L3161S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0268Block0007
