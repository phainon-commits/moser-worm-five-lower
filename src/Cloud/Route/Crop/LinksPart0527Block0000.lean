import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0527Block0000
import Cloud.Route.Crop.Target0527
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0527Block0000
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((527,258,2,0),[(14148475504056880,18864634005409174),(311266461089251372,318340698841279812),(14148475504056880,21222713256085320),(-23117422743655867,-21757574346970227),(6458161865649291,8610882487532388),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-8159090380113836,-5439393586742557),(0,3111152915574054)]),((527,326,0,0),[(15327515129394953,16506554754733027),(314803579965265592,318340698841279812),(7074237752028440,14148475504056880),(-22097536446141637,-21757574346970227),(8610882487532388,9873944745202149),(-21328455521803678,-16506960847967935),(12916323731298582,13074906643105374),(-10878787173485114,-8159090380113836),(0,4305441243766194)]),((527,326,1,0),[(14148475504056880,16506554754733027),(314803579965265592,318340698841279812),(0,7074237752028440),(-23117422743655867,-21757574346970227),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(12916323731298582,14059292641016911),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388)]),((527,326,2,0),[(14148475504056880,16506554754733027),(314803579965265592,318340698841279812),(7074237752028440,14148475504056880),(-23117422743655867,-21757574346970227),(8610882487532388,10759023849314376),(-21757574346970227,-16318180760227671),(10208985175592779,12916323731298582),(-5439393586742557,0),(0,4305441243766194)]),((527,326,3,0),[(14148475504056880,16506554754733027),(314803579965265592,318340698841279812),(0,7074237752028440),(-23117422743655867,-21757574346970227),(8610882487532388,10759023849314376),(-21757574346970227,-16318180760227671),(10208985175592779,12916323731298582),(-5439393586742557,0),(4305441243766194,7723353425222873)]),((527,326,4,0),[(14148475504056880,16506554754733027),(314803579965265592,318340698841279812),(0,7074237752028440),(-23117422743655867,-21757574346970227),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(12916323731298582,14801557917201607),(-5439393586742557,0),(0,4305441243766194)]),((527,326,5,0),[(14148475504056880,16506554754733027),(314803579965265592,318340698841279812),(7074237752028440,14148475504056880),(-23117422743655867,-21757574346970227),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(12916323731298582,14801557917201607),(-5439393586742557,0),(0,4305441243766194)]),((527,326,6,0),[(14148475504056880,16506554754733027),(314803579965265592,318340698841279812),(0,7074237752028440),(-23117422743655867,-21757574346970227),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(12916323731298582,14801557917201607),(-5439393586742557,0),(4305441243766194,8610882487532388)]),((527,328,0,0),[(16506554754733027,17685594380071100),(311266461089251372,318340698841279812),(7074237752028440,14148475504056880),(-24477271140341506,-21757574346970227),(10225422953944710,10760303592184489),(-21757574346970227,-16318180760227671),(11373643421116523,12916323731298582),(-10044240618919805,-5439393586742557),(0,4305441243766194)]),((527,328,1,0),[(16506554754733027,17685594380071100),(311266461089251372,318340698841279812),(7074237752028440,14148475504056880),(-24477271140341506,-21757574346970227),(9687242798473936,10225422953944710),(-21757574346970227,-16318180760227671),(10980162840809252,12916323731298582),(-10878787173485114,-5439393586742557),(0,4305441243766194)]),((527,328,2,0),[(16506554754733027,17685594380071100),(311266461089251372,318340698841279812),(7074237752028440,14148475504056880),(-24477271140341506,-21757574346970227),(9149062643003162,9687242798473936),(-21757574346970227,-16318180760227671),(10599512115120435,12916323731298582),(-10878787173485114,-5439393586742557),(0,4305441243766194)]),((527,328,3,0),[(16506554754733027,17685594380071100),(311266461089251372,318340698841279812),(7074237752028440,14148475504056880),(-24477271140341506,-21757574346970227),(8610882487532388,9149062643003162),(-21757574346970227,-16318180760227671),(10220895575311308,12916323731298582),(-10878787173485114,-5439393586742557),(0,4305441243766194)]),((527,328,4,0),[(16506554754733027,17685594380071100),(311266461089251372,318340698841279812),(0,7074237752028440),(-24477271140341506,-21757574346970227),(9687242798473936,10225422953944710),(-21757574346970227,-16318180760227671),(11053069273304947,12916323731298582),(-9605129567188017,-5439393586742557),(962878247243096,4305441243766194)]),((527,328,5,0),[(16506554754733027,17685594380071100),(311266461089251372,318340698841279812),(0,7074237752028440),(-24477271140341506,-21757574346970227),(9149062643003162,9687242798473936),(-21757574346970227,-16318180760227671),(10646532577533944,12916323731298582),(-9821842060681145,-5439393586742557),(788962200000974,4305441243766194)]),((527,328,6,0),[(16506554754733027,17685594380071100),(311266461089251372,318340698841279812),(0,7074237752028440),(-24477271140341506,-21757574346970227),(8610882487532388,9149062643003162),(-21757574346970227,-16318180760227671),(10258238702845523,12572122618977911),(-9865218570564156,-5439393586742557),(647199692370457,4305441243766194)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0527.rows batchQueries = true := by native_decide
theorem linksP527L258S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L258S0O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L258S0O0.localLedger at h
  simp at h
theorem linksP527L258S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L258S2O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L258S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP527L326S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L326S0O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L326S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP527L326S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L326S1O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L326S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP527L326S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L326S2O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L326S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP527L326S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L326S3O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L326S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP527L326S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L326S4O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L326S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP527L326S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L326S5O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L326S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP527L326S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L326S6O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L326S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP527L328S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L328S0O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L328S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP527L328S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L328S1O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L328S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP527L328S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L328S2O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L328S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP527L328S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L328S3O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L328S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP527L328S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L328S4O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L328S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP527L328S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L328S5O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L328S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP527L328S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L328S6O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L328S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0527Block0000
