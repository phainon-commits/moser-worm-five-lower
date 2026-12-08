import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0268Block0003
import Cloud.Route.Crop.Target0268
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0268Block0003
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((268,2059,8,0),[(16506554754733027,18864634005409174),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(1127777007167312,4305441243766194),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]),((268,2059,15,0),[(16506554754733027,18864634005409174),(127336279536511924,134410517288540364),(21222713256085320,28296951008113761),(-16318180760227671,-13598483966856393),(0,3887398391379215),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-7337727122665736,-4305441243766195)]),((268,2059,16,0),[(16506554754733027,18864634005409174),(127336279536511924,134410517288540364),(21222713256085320,28296951008113761),(-13598483966856393,-10878787173485114),(0,4079800093795827),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-7337727122665736,-4305441243766195)]),((268,2059,19,0),[(16506554754733027,18864634005409174),(127336279536511924,134410517288540364),(21222713256085320,28296951008113761),(-16318180760227671,-13598483966856393),(0,3887250673311438),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-5439393586742557,0),(-7567388365807480,-4305441243766195)]),((268,2059,20,0),[(16506554754733027,18864634005409174),(127336279536511924,134410517288540364),(21222713256085320,28296951008113761),(-13598483966856393,-10878787173485114),(0,4079694169132591),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-5439393586742557,0),(-7567388365807480,-4305441243766195)]),((268,2129,2,0),[(9432317002704587,18864634005409174),(134410517288540364,137947636164554584),(14148475504056880,21222713256085320),(-21757574346970227,-19037877553598949),(2152720621883097,4305441243766194),(-20397725950284588,-19037877553598949),(4305441243766194,7909271385327952),(-8159090380113836,-5439393586742557),(-4305441243766195,0)]),((268,2182,0,0),[(16506554754733027,17685594380071100),(134410517288540364,141484755040568805),(14148475504056880,21222713256085320),(-19037877553598949,-16318180760227671),(538180155470774,1076360310941548),(-16318180760227671,-13598483966856393),(0,2152720621883097),(-5439393586742557,-2719696793371279),(-6183982720334976,-4305441243766195)]),((268,2182,1,0),[(16506554754733027,17685594380071100),(134410517288540364,141484755040568805),(14148475504056880,21222713256085320),(-19037877553598949,-16318180760227671),(0,538180155470774),(-16318180760227671,-13598483966856393),(0,2152720621883097),(-5439393586742557,-2719696793371279),(-6313457246454206,-4305441243766195)]),((268,2182,3,0),[(16506554754733027,18864634005409174),(134410517288540364,141484755040568805),(14148475504056880,21222713256085320),(-19037877553598949,-16318180760227671),(0,2152720621883097),(-13598483966856393,-10878787173485114),(0,4000517284803716),(-5439393586742557,-2719696793371279),(-7723332528520602,-4305441243766195)]),((268,2182,4,0),[(16506554754733027,18864634005409174),(134410517288540364,141484755040568805),(21222713256085320,28296951008113761),(-21757574346970227,-19037877553598949),(0,2152720621883097),(-16318180760227671,-13598483966856393),(0,2939684664801401),(-5439393586742557,-2719696793371279),(-6597740307604520,-4305441243766195)]),((268,2182,5,0),[(16506554754733027,18864634005409174),(134410517288540364,141484755040568805),(21222713256085320,28296951008113761),(-19037877553598949,-16318180760227671),(0,2152720621883097),(-16318180760227671,-13598483966856393),(0,4025064424788677),(-5439393586742557,-2719696793371279),(-6986097592975694,-4305441243766195)]),((268,2182,7,0),[(16506554754733027,18864634005409174),(134410517288540364,141484755040568805),(21222713256085320,28296951008113761),(-19037877553598949,-16318180760227671),(0,2152720621883097),(-13598483966856393,-10878787173485114),(0,3119421524489906),(-5439393586742557,-2719696793371279),(-6950237410726779,-4305441243766195)]),((268,2182,12,0),[(16506554754733027,18864634005409174),(134410517288540364,141484755040568805),(21222713256085320,28296951008113761),(-21757574346970227,-19037877553598949),(0,3425823384706103),(-16318180760227671,-13598483966856393),(265189239882143,4305441243766194),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]),((268,2182,13,0),[(16506554754733027,18864634005409174),(134410517288540364,141484755040568805),(21222713256085320,28296951008113761),(-19037877553598949,-16318180760227671),(0,3958697939527864),(-16318180760227671,-13598483966856393),(0,4305441243766194),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0268.rows batchQueries = true := by native_decide
theorem linksP268L2059S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P268L2059S8O0.localLedger k = some b → Target0268.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P268L2059S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP268L2059S15O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P268L2059S15O0.localLedger k = some b → Target0268.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P268L2059S15O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP268L2059S16O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P268L2059S16O0.localLedger k = some b → Target0268.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P268L2059S16O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP268L2059S19O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P268L2059S19O0.localLedger k = some b → Target0268.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P268L2059S19O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP268L2059S20O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P268L2059S20O0.localLedger k = some b → Target0268.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P268L2059S20O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP268L2129S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P268L2129S2O0.localLedger k = some b → Target0268.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P268L2129S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP268L2182S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P268L2182S0O0.localLedger k = some b → Target0268.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P268L2182S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP268L2182S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P268L2182S1O0.localLedger k = some b → Target0268.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P268L2182S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP268L2182S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P268L2182S2O0.localLedger k = some b → Target0268.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P268L2182S2O0.localLedger at h
  simp at h
theorem linksP268L2182S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P268L2182S3O0.localLedger k = some b → Target0268.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P268L2182S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP268L2182S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P268L2182S4O0.localLedger k = some b → Target0268.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P268L2182S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP268L2182S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P268L2182S5O0.localLedger k = some b → Target0268.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P268L2182S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP268L2182S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P268L2182S6O0.localLedger k = some b → Target0268.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P268L2182S6O0.localLedger at h
  simp at h
theorem linksP268L2182S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P268L2182S7O0.localLedger k = some b → Target0268.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P268L2182S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP268L2182S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P268L2182S12O0.localLedger k = some b → Target0268.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P268L2182S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP268L2182S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P268L2182S13O0.localLedger k = some b → Target0268.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P268L2182S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0268Block0003
