import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0783Block0049
import Cloud.Route.Crop.Target0783
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0783Block0049
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((783,6488,7,0),[(14148475504056880,16506554754733027),(431528502873734856,438602740625763297),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(12916323731298582,16622177337954881),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]),((783,6488,8,0),[(14148475504056880,16506554754733027),(431528502873734856,438602740625763297),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(8641275660121645,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]),((783,6488,10,0),[(14148475504056880,16506554754733027),(431528502873734856,438602740625763297),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(12916323731298582,17143837569416520),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]),((783,6488,16,0),[(14148475504056880,16506554754733027),(438602740625763297,445676978377791737),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(12916323731298582,14654874596474239),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]),((783,6488,17,0),[(14148475504056880,16506554754733027),(438602740625763297,445676978377791737),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(12916323731298582,14617282870240593),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]),((783,6488,20,0),[(14148475504056880,16506554754733027),(438602740625763297,445676978377791737),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(9287437723137957,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]),((783,6490,0,0),[(16506554754733027,17685594380071100),(431528502873734856,438602740625763297),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(10225422953944710,10763603109415485),(-21757574346970227,-16318180760227671),(10490038615378313,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]),((783,6490,1,0),[(16506554754733027,17685594380071100),(431528502873734856,438602740625763297),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(9687242798473936,10225422953944710),(-21757574346970227,-16318180760227671),(10093125211291075,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]),((783,6490,2,0),[(16506554754733027,17685594380071100),(431528502873734856,438602740625763297),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(9149062643003162,9687242798473936),(-21757574346970227,-16318180760227671),(9696211807203837,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]),((783,6490,3,0),[(16506554754733027,17685594380071100),(431528502873734856,438602740625763297),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(8610882487532388,9149062643003162),(-21757574346970227,-16318180760227671),(9299297682540659,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]),((783,6490,4,0),[(16506554754733027,17685594380071100),(431528502873734856,438602740625763297),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(10225422953944710,10763603109415485),(-21757574346970227,-16318180760227671),(10664884205583524,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]),((783,6490,5,0),[(16506554754733027,17685594380071100),(431528502873734856,438602740625763297),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(9687242798473936,10225422953944710),(-21757574346970227,-16318180760227671),(10283033000378034,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]),((783,6490,6,0),[(16506554754733027,17685594380071100),(431528502873734856,438602740625763297),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(9149062643003162,9687242798473936),(-21757574346970227,-16318180760227671),(9901181074596604,12916323731298582),(-5439393586742557,-2719696793371279),(0,4244773793617842)]),((783,6490,8,0),[(16506554754733027,18864634005409174),(431528502873734856,438602740625763297),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(8681925510646262,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]),((783,6490,12,0),[(16506554754733027,18864634005409174),(438602740625763297,445676978377791737),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(12916323731298582,16352719406201930),(-5439393586742557,-2719696793371279),(0,4305441243766194)]),((783,6498,0,0),[(16506554754733027,17096074567402063),(431528502873734856,438602740625763297),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(10225422953944710,10763603109415485),(-10878787173485114,-8159090380113836),(10806030620785017,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0783.rows batchQueries = true := by native_decide
theorem linksP783L6488S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L6488S7O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L6488S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP783L6488S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L6488S8O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L6488S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP783L6488S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L6488S10O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L6488S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP783L6488S16O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L6488S16O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L6488S16O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP783L6488S17O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L6488S17O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L6488S17O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP783L6488S20O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L6488S20O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L6488S20O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP783L6490S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L6490S0O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L6490S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP783L6490S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L6490S1O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L6490S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP783L6490S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L6490S2O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L6490S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP783L6490S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L6490S3O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L6490S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP783L6490S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L6490S4O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L6490S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP783L6490S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L6490S5O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L6490S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP783L6490S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L6490S6O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L6490S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP783L6490S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L6490S8O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L6490S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP783L6490S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L6490S12O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L6490S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP783L6498S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L6498S0O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L6498S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0783Block0049
