import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0783Block0050
import Cloud.Route.Crop.Target0783
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0783Block0050
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((783,6498,1,0),[(16506554754733027,17685594380071100),(431528502873734856,438602740625763297),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(9687242798473936,10225422953944710),(-10878787173485114,-5439393586742557),(10335813746858936,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]),((783,6498,2,0),[(16506554754733027,17685594380071100),(431528502873734856,438602740625763297),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(9149062643003162,9687242798473936),(-10878787173485114,-5593430384941494),(9995889252744414,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]),((783,6507,0,0),[(14148475504056880,16506554754733027),(435065621749749076,438602740625763297),(10611356628042660,14148475504056880),(-16318180760227671,-14958332363542032),(10763603109415485,11032693187150872),(-14958332363542032,-13598483966856393),(12647233653563194,12916323731298582),(-5439393586742557,-2719696793371279),(121962521940775,2152720621883097)]),((783,6507,2,0),[(14148475504056880,16506554754733027),(435065621749749076,438602740625763297),(7074237752028440,10611356628042660),(-14958332363542032,-13598483966856393),(10763603109415485,11839963420357033),(-16232388268190173,-13598483966856393),(12378143575827807,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4103650436846441)]),((783,6522,1,0),[(16506554754733027,17685594380071100),(431528502873734856,438602740625763297),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(11301783264886259,11839963420357033),(-20931617057614240,-16318180760227671),(11326875160282146,12916323731298582),(-5439393586742557,-2719696793371279),(0,4287755427885526)]),((783,6522,2,0),[(16506554754733027,17685594380071100),(431528502873734856,438602740625763297),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(10763603109415485,11301783264886259),(-21757574346970227,-16318180760227671),(10890248654392786,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]),((783,6522,3,0),[(16506554754733027,17685594380071100),(431528502873734856,438602740625763297),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(10763603109415485,11301783264886259),(-21757574346970227,-16318180760227671),(11054057182919207,12916323731298582),(-5439393586742557,-2719696793371279),(0,4269007483068738)]),((783,6522,4,0),[(16506554754733027,18864634005409174),(424454265121706416,431528502873734856),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(10763603109415485,12916323731298582),(-21757574346970227,-16318180760227671),(12916323731298582,17112222300032379),(-5439393586742557,-2719696793371279),(0,4305441243766194)]),((783,6522,7,0),[(16506554754733027,18864634005409174),(431528502873734856,438602740625763297),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(10763603109415485,12916323731298582),(-16318180760227671,-10878787173485114),(9185283833798207,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]),((783,6522,9,0),[(16506554754733027,18864634005409174),(431528502873734856,438602740625763297),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(10763603109415485,12916323731298582),(-16318180760227671,-10878787173485114),(12916323731298582,16659018944634593),(-5439393586742557,-2719696793371279),(0,4305441243766194)]),((783,6522,10,0),[(16506554754733027,18864634005409174),(431528502873734856,438602740625763297),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(10763603109415485,12916323731298582),(-21748825834478082,-16318180760227671),(10323090537479659,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]),((783,6522,13,0),[(16506554754733027,18864634005409174),(424454265121706416,431528502873734856),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(10763603109415485,12916323731298582),(-16318180760227671,-10878787173485114),(9274064554260458,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]),((783,6522,14,0),[(16506554754733027,18864634005409174),(431528502873734856,438602740625763297),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(10763603109415485,12916323731298582),(-16318180760227671,-10878787173485114),(8653916723843719,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0783.rows batchQueries = true := by native_decide
theorem linksP783L6498S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L6498S1O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L6498S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP783L6498S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L6498S2O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L6498S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP783L6507S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L6507S0O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L6507S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP783L6507S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L6507S2O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L6507S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP783L6522S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L6522S0O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L6522S0O0.localLedger at h
  simp at h
theorem linksP783L6522S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L6522S1O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L6522S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP783L6522S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L6522S2O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L6522S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP783L6522S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L6522S3O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L6522S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP783L6522S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L6522S4O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L6522S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP783L6522S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L6522S6O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L6522S6O0.localLedger at h
  simp at h
theorem linksP783L6522S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L6522S7O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L6522S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP783L6522S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L6522S8O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L6522S8O0.localLedger at h
  simp at h
theorem linksP783L6522S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L6522S9O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L6522S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP783L6522S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L6522S10O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L6522S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP783L6522S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L6522S13O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L6522S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP783L6522S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L6522S14O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L6522S14O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0783Block0050
