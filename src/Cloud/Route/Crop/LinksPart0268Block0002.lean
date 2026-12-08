import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0268Block0002
import Cloud.Route.Crop.Target0268
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0268Block0002
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((268,2013,3,0),[(14148475504056880,16506554754733027),(127336279536511924,134410517288540364),(14148475504056880,21222713256085320),(-19037877553598949,-16318180760227671),(2152720621883097,4305441243766194),(-16318180760227671,-13598483966856393),(447458924001082,4305441243766194),(-8159090380113836,-5439393586742557),(-4305441243766195,0)]),((268,2013,4,0),[(14148475504056880,16506554754733027),(127336279536511924,134410517288540364),(21222713256085320,28296951008113761),(-19037877553598949,-16318180760227671),(2152720621883097,4305441243766194),(-16318180760227671,-13598483966856393),(888554441872675,4305441243766194),(-10878787173485114,-8159090380113836),(-4305441243766195,0)]),((268,2013,5,0),[(14148475504056880,16506554754733027),(127336279536511924,134410517288540364),(21222713256085320,28296951008113761),(-19037877553598949,-16318180760227671),(2152720621883097,4305441243766194),(-16318180760227671,-13598483966856393),(575460592898177,4305441243766194),(-8159090380113836,-5439393586742557),(-4305441243766195,0)]),((268,2013,6,0),[(14148475504056880,16506554754733027),(127336279536511924,134410517288540364),(21222713256085320,28296951008113761),(-19037877553598949,-16318180760227671),(2152720621883097,4305441243766194),(-13598483966856393,-10878787173485114),(1252572833705659,4305441243766194),(-10878787173485114,-8159090380113836),(-4305441243766195,0)]),((268,2013,7,0),[(14148475504056880,16506554754733027),(127336279536511924,134410517288540364),(21222713256085320,28296951008113761),(-19037877553598949,-16318180760227671),(2152720621883097,4305441243766194),(-13598483966856393,-10878787173485114),(939515013528179,4305441243766194),(-8159090380113836,-5439393586742557),(-4305441243766195,0)]),((268,2013,8,0),[(14148475504056880,16506554754733027),(127336279536511924,134410517288540364),(21222713256085320,28296951008113761),(-19037877553598949,-16318180760227671),(2944667447429122,4305441243766194),(-13598483966856393,-10878787173485114),(4305441243766194,6053074968670332),(-10878787173485114,-8159090380113836),(-2425294324002248,0)]),((268,2014,0,0),[(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(3229080932824645,4305441243766194),(-16318180760227671,-13598483966856393),(1694473234902655,4305441243766194),(-8159090380113836,-5439393586742557),(-3639920908111594,0)]),((268,2014,1,0),[(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(2152720621883097,3229080932824645),(-16318180760227671,-13598483966856393),(1141987485287531,4305441243766194),(-8159090380113836,-5439393586742557),(-3880547155338089,0)]),((268,2014,6,0),[(16506554754733027,18864634005409174),(127336279536511924,134410517288540364),(21222713256085320,28296951008113761),(-21757574346970227,-16318180760227671),(0,3849625800584534),(-16318180760227671,-13598483966856393),(0,4305441243766194),(-8159090380113836,-5439393586742557),(-7568825194232596,-4305441243766195)]),((268,2014,12,0),[(16506554754733027,18864634005409174),(127336279536511924,134410517288540364),(21222713256085320,28296951008113761),(-21757574346970227,-16318180760227671),(1368597809897709,4305441243766194),(-16318180760227671,-13598483966856393),(4305441243766194,7914358651467029),(-8159090380113836,-5439393586742557),(-3883865407543536,0)]),((268,2059,0,0),[(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(3229080932824645,4305441243766194),(-13598483966856393,-10878787173485114),(1919972431412768,4305441243766194),(-10878787173485114,-5439393586742557),(-4096703364205244,0)]),((268,2059,1,0),[(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(2152720621883097,3229080932824645),(-13598483966856393,-10878787173485114),(1387304681885895,4305441243766194),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]),((268,2059,2,0),[(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(3229080932824645,4305441243766194),(-16318180760227671,-13598483966856393),(1519856787846485,4305441243766194),(-10878787173485114,-5439393586742557),(-4098094075770176,0)]),((268,2059,3,0),[(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(2152720621883097,3229080932824645),(-16318180760227671,-13598483966856393),(944703880874850,4305441243766194),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]),((268,2059,4,0),[(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(1076360310941548,2152720621883097),(-16318180760227671,-13598483966856393),(369970349100516,4305441243766194),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]),((268,2059,7,0),[(16506554754733027,18864634005409174),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(1395870888665124,4305441243766194),(-16318180760227671,-10878787173485114),(4305441243766194,8481956319703788),(-10878787173485114,-5439393586742557),(-4305441243766195,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0268.rows batchQueries = true := by native_decide
theorem linksP268L2013S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P268L2013S3O0.localLedger k = some b → Target0268.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P268L2013S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP268L2013S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P268L2013S4O0.localLedger k = some b → Target0268.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P268L2013S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP268L2013S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P268L2013S5O0.localLedger k = some b → Target0268.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P268L2013S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP268L2013S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P268L2013S6O0.localLedger k = some b → Target0268.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P268L2013S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP268L2013S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P268L2013S7O0.localLedger k = some b → Target0268.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P268L2013S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP268L2013S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P268L2013S8O0.localLedger k = some b → Target0268.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P268L2013S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP268L2014S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P268L2014S0O0.localLedger k = some b → Target0268.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P268L2014S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP268L2014S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P268L2014S1O0.localLedger k = some b → Target0268.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P268L2014S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP268L2014S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P268L2014S6O0.localLedger k = some b → Target0268.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P268L2014S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP268L2014S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P268L2014S12O0.localLedger k = some b → Target0268.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P268L2014S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP268L2059S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P268L2059S0O0.localLedger k = some b → Target0268.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P268L2059S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP268L2059S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P268L2059S1O0.localLedger k = some b → Target0268.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P268L2059S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP268L2059S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P268L2059S2O0.localLedger k = some b → Target0268.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P268L2059S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP268L2059S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P268L2059S3O0.localLedger k = some b → Target0268.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P268L2059S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP268L2059S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P268L2059S4O0.localLedger k = some b → Target0268.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P268L2059S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP268L2059S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P268L2059S7O0.localLedger k = some b → Target0268.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P268L2059S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0268Block0002
