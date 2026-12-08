import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0527Block0051
import Cloud.Route.Crop.Target0527
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0527Block0051
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((527,4346,20,0),[(16506554754733027,18864634005409174),(318340698841279812,325414936593308252),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(12916323731298582,15885010857124309),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((527,4346,27,0),[(16506554754733027,18864634005409174),(318340698841279812,325414936593308252),(0,7074237752028440),(-16318180760227671,-10878787173485114),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(12916323731298582,15828881594248465),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((527,4346,28,0),[(16506554754733027,18864634005409174),(318340698841279812,325414936593308252),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(12916323731298582,15828877270792823),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((527,4350,0,0),[(16506554754733027,17685594380071100),(311266461089251372,318340698841279812),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(9687242798473936,10225422953944710),(-10878787173485114,-5439393586742557),(10855230104842233,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((527,4350,1,0),[(16506554754733027,17685594380071100),(311266461089251372,318340698841279812),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(9149062643003162,9687242798473936),(-10878787173485114,-5439393586742557),(10497426680495021,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((527,4350,2,0),[(16506554754733027,17685594380071100),(311266461089251372,318340698841279812),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(8610882487532388,9149062643003162),(-10878787173485114,-5439393586742557),(10145526214251397,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((527,4350,3,0),[(16506554754733027,17685594380071100),(311266461089251372,318340698841279812),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(9149062643003162,9687242798473936),(-10878787173485114,-5439393586742557),(10711877286111299,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((527,4350,4,0),[(16506554754733027,17685594380071100),(311266461089251372,318340698841279812),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(8610882487532388,9149062643003162),(-10878787173485114,-5439393586742557),(10371560078109271,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((527,4350,5,0),[(16506554754733027,18864634005409174),(311266461089251372,318340698841279812),(0,7074237752028440),(-16318180760227671,-10878787173485114),(8610882487532388,10763603109415485),(-10878787173485114,-5439393586742557),(12916323731298582,15804379850547748),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((527,4350,6,0),[(16506554754733027,18864634005409174),(311266461089251372,318340698841279812),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(8610882487532388,10763603109415485),(-10878787173485114,-5439393586742557),(12916323731298582,15804376247668046),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((527,4356,0,0),[(16506554754733027,17685594380071100),(311266461089251372,318340698841279812),(7074237752028440,14148475504056880),(-10878787173485114,-8159090380113836),(9687242798473936,10225422953944710),(-10878787173485114,-5439393586742557),(10634928422590076,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((527,4356,1,0),[(16506554754733027,17685594380071100),(311266461089251372,318340698841279812),(7074237752028440,14148475504056880),(-10878787173485114,-8159090380113836),(9149062643003162,9687242798473936),(-10878787173485114,-5439393586742557),(10264737577251804,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((527,4356,2,0),[(16506554754733027,18864634005409174),(311266461089251372,318340698841279812),(0,7074237752028440),(-10878787173485114,-5439393586742557),(8610882487532388,10763603109415485),(-10878787173485114,-5439393586742557),(12916323731298582,16177890389243348),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((527,4356,3,0),[(16506554754733027,18864634005409174),(311266461089251372,318340698841279812),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(8610882487532388,10763603109415485),(-10878787173485114,-5439393586742557),(12916323731298582,16177886065787705),(-8159090380113836,-5439393586742557),(0,4305441243766194)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0527.rows batchQueries = true := by native_decide
theorem linksP527L4346S20O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L4346S20O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L4346S20O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP527L4346S27O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L4346S27O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L4346S27O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP527L4346S28O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L4346S28O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L4346S28O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP527L4350S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L4350S0O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L4350S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP527L4350S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L4350S1O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L4350S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP527L4350S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L4350S2O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L4350S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP527L4350S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L4350S3O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L4350S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP527L4350S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L4350S4O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L4350S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP527L4350S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L4350S5O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L4350S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP527L4350S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L4350S6O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L4350S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP527L4356S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L4356S0O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L4356S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP527L4356S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L4356S1O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L4356S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP527L4356S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L4356S2O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L4356S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP527L4356S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L4356S3O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L4356S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP527L4381S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L4381S0O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L4381S0O0.localLedger at h
  simp at h
theorem linksP527L4384S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L4384S0O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L4384S0O0.localLedger at h
  simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0527Block0051
