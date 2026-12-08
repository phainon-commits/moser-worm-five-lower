import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0783Block0051
import Cloud.Route.Crop.Target0783
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0783Block0051
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((783,6522,21,0),[(16506554754733027,18864634005409174),(445676978377791737,452751216129820178),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(10763603109415485,12916323731298582),(-21757574346970227,-16318180760227671),(12916323731298582,17180820408980546),(-5439393586742557,-2719696793371279),(0,4305441243766194)]),((783,6522,24,0),[(16506554754733027,18864634005409174),(438602740625763297,445676978377791737),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(10763603109415485,12916323731298582),(-16318180760227671,-10878787173485114),(12916323731298582,16747028648840637),(-5439393586742557,-2719696793371279),(0,4305441243766194)]),((783,6522,25,0),[(16506554754733027,18864634005409174),(445676978377791737,452751216129820178),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(10763603109415485,12916323731298582),(-16318180760227671,-10878787173485114),(12916323731298582,15873932002040977),(-5439393586742557,-2719696793371279),(0,4305441243766194)]),((783,6522,26,0),[(16506554754733027,18864634005409174),(438602740625763297,445676978377791737),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(10763603109415485,12916323731298582),(-21757574346970227,-16318180760227671),(10178781514475841,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]),((783,6522,27,0),[(16506554754733027,18864634005409174),(445676978377791737,452751216129820178),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(10763603109415485,12916323731298582),(-21757574346970227,-16318180760227671),(9725167430792038,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]),((783,6522,31,0),[(16506554754733027,18864634005409174),(445676978377791737,452751216129820178),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(10763603109415485,12916323731298582),(-16318180760227671,-10878787173485114),(12916323731298582,16426658424020188),(-5439393586742557,-2719696793371279),(0,4305441243766194)]),((783,6532,1,0),[(16506554754733027,17685594380071100),(431528502873734856,438602740625763297),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(11301783264886259,11839963420357033),(-10878787173485114,-6462441366159203),(11374097383958962,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]),((783,6532,2,0),[(16506554754733027,17685594380071100),(431528502873734856,438602740625763297),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(10763603109415485,11301783264886259),(-10878787173485114,-5704395476880201),(11026162967691185,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]),((783,6532,4,0),[(16506554754733027,18864634005409174),(424454265121706416,431528502873734856),(7074237752028440,14148475504056880),(-14844902721743242,-10878787173485114),(10813301232023444,12916323731298582),(-10878787173485114,-6790097334312827),(12916323731298582,15437554094851047),(-5439393586742557,-2719696793371279),(0,4305441243766194)]),((783,6532,5,0),[(16506554754733027,18864634005409174),(431528502873734856,438602740625763297),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(10763603109415485,12916323731298582),(-10878787173485114,-5439393586742557),(12916323731298582,16636855469860407),(-5439393586742557,-2719696793371279),(0,4305441243766194)]),((783,6532,6,0),[(16506554754733027,18864634005409174),(438602740625763297,445676978377791737),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(10763603109415485,12916323731298582),(-10878787173485114,-5439393586742557),(12916323731298582,15876965626749974),(-5439393586742557,-2719696793371279),(0,4305441243766194)]),((783,6706,0,0),[(9432317002704587,11790396253380733),(438602740625763297,452751216129820178),(1768559438007110,3537118876014220),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(1442622576252872,8610882487532388),(-2719696793371279,0),(2152720621883097,4305441243766194)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0783.rows batchQueries = true := by native_decide
theorem linksP783L6522S17O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L6522S17O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L6522S17O0.localLedger at h
  simp at h
theorem linksP783L6522S21O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L6522S21O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L6522S21O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP783L6522S24O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L6522S24O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L6522S24O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP783L6522S25O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L6522S25O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L6522S25O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP783L6522S26O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L6522S26O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L6522S26O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP783L6522S27O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L6522S27O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L6522S27O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP783L6522S31O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L6522S31O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L6522S31O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP783L6532S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L6532S0O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L6532S0O0.localLedger at h
  simp at h
theorem linksP783L6532S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L6532S1O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L6532S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP783L6532S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L6532S2O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L6532S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP783L6532S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L6532S3O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L6532S3O0.localLedger at h
  simp at h
theorem linksP783L6532S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L6532S4O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L6532S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP783L6532S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L6532S5O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L6532S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP783L6532S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L6532S6O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L6532S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP783L6706S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L6706S0O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L6706S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP783L6706S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L6706S1O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L6706S1O0.localLedger at h
  simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0783Block0051
