import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0268Block0000
import Cloud.Route.Crop.Target0268
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0268Block0000
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((268,33,0,0),[(0,18864634005409174),(134410517288540364,141484755040568805),(0,14148475504056880),(-23117422743655867,-21757574346970227),(0,4239076199657263),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-16318180760227671,-10878787173485114),(-4305441243766195,0)]),((268,622,0,0),[(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(9727076909039105,10611356628042660),(-16318180760227671,-13598483966856393),(3767261088295419,4305441243766194),(-10878787173485114,-8159090380113836),(4305441243766194,7789827276298802),(-2719696793371279,0),(-1614540466412324,-1076360310941549)]),((268,929,0,0),[(16506554754733027,17685594380071100),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(8072702332061613,8610882487532388),(-13598483966856393,-10878787173485114),(8610882487532388,10269293778922823),(-10878787173485114,-5439393586742557),(-1889083502576531,0)]),((268,929,1,0),[(16506554754733027,17685594380071100),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(8072702332061613,8610882487532388),(-16318180760227671,-13598483966856393),(8610882487532388,10771734808902666),(-10878787173485114,-5439393586742557),(-1906055227700284,0)]),((268,929,4,0),[(16506554754733027,18864634005409174),(113187804032455044,120262041784483484),(14148475504056880,21222713256085320),(-16318180760227671,-13598483966856393),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12306135701529767),(-10878787173485114,-5439393586742557),(-3119689578739727,0)]),((268,992,0,0),[(16506554754733027,17685594380071100),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(7534522176590839,8072702332061613),(-13598483966856393,-10878787173485114),(6881678212879391,8610882487532388),(-5439393586742557,0),(-2352209188673340,0)]),((268,992,1,0),[(16506554754733027,17685594380071100),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(7534522176590839,8072702332061613),(-16318180760227671,-13598483966856393),(6631574950885028,8610882487532388),(-5439393586742557,0),(-2360724234560802,0)]),((268,992,2,0),[(16506554754733027,17685594380071100),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(6458161865649291,6996342021120065),(-16318180760227671,-13598483966856393),(6043998594125314,8610882487532388),(-5439393586742557,0),(-2550304882170828,0)]),((268,992,3,0),[(16506554754733027,18864634005409174),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-5439393586742557,0),(-4245901494964536,0)]),((268,992,4,0),[(16506554754733027,18864634005409174),(120262041784483484,127336279536511924),(14148475504056880,21222713256085320),(-16318180760227671,-13598483966856393),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(4337818161919315,8610882487532388),(-5439393586742557,0),(-2897354431183820,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0268.rows batchQueries = true := by native_decide
theorem linksP268L33S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P268L33S0O0.localLedger k = some b → Target0268.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P268L33S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP268L622S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P268L622S0O0.localLedger k = some b → Target0268.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P268L622S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP268L915S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P268L915S0O0.localLedger k = some b → Target0268.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P268L915S0O0.localLedger at h
  simp at h
theorem linksP268L915S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P268L915S1O0.localLedger k = some b → Target0268.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P268L915S1O0.localLedger at h
  simp at h
theorem linksP268L915S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P268L915S2O0.localLedger k = some b → Target0268.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P268L915S2O0.localLedger at h
  simp at h
theorem linksP268L929S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P268L929S0O0.localLedger k = some b → Target0268.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P268L929S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP268L929S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P268L929S1O0.localLedger k = some b → Target0268.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P268L929S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP268L929S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P268L929S2O0.localLedger k = some b → Target0268.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P268L929S2O0.localLedger at h
  simp at h
theorem linksP268L929S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P268L929S3O0.localLedger k = some b → Target0268.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P268L929S3O0.localLedger at h
  simp at h
theorem linksP268L929S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P268L929S4O0.localLedger k = some b → Target0268.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P268L929S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP268L992S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P268L992S0O0.localLedger k = some b → Target0268.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P268L992S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP268L992S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P268L992S1O0.localLedger k = some b → Target0268.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P268L992S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP268L992S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P268L992S2O0.localLedger k = some b → Target0268.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P268L992S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP268L992S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P268L992S3O0.localLedger k = some b → Target0268.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P268L992S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP268L992S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P268L992S4O0.localLedger k = some b → Target0268.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P268L992S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP268L992S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P268L992S5O0.localLedger k = some b → Target0268.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P268L992S5O0.localLedger at h
  simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0268Block0000
