import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0781Block0001
import Cloud.Route.Crop.Target0781
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0781Block0001
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((781,131,2,0),[(16506554754733027,18864634005409174),(431528502873734856,438602740625763297),(0,14148475504056880),(-24477271140341506,-21757574346970227),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(9056496016550159,12916323731298582),(-10878787173485114,-5439393586742557),(-3578280680443729,0)]),((781,131,5,0),[(16506554754733027,18864634005409174),(431528502873734856,438602740625763297),(0,14148475504056880),(-24477271140341506,-21757574346970227),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(9059747255193150,12916323731298582),(-5439393586742557,0),(-3318891356305698,0)]),((781,139,0,0),[(16506554754733027,17685594380071100),(438602740625763297,445676978377791737),(7074237752028440,14148475504056880),(-24477271140341506,-21757574346970227),(8610882487532388,9149062643003162),(-21757574346970227,-16318180760227671),(9017276509267196,12665868107669374),(-10878787173485114,-5439393586742557),(-2196267187688039,0)]),((781,139,1,0),[(16506554754733027,18864634005409174),(445676978377791737,452751216129820178),(0,14148475504056880),(-24477271140341506,-21757574346970227),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(-3578280680443729,0)]),((781,139,2,0),[(16506554754733027,18864634005409174),(438602740625763297,445676978377791737),(0,14148475504056880),(-24477271140341506,-21757574346970227),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(-3578280680443729,0)]),((781,139,3,0),[(16506554754733027,18864634005409174),(445676978377791737,452751216129820178),(0,14148475504056880),(-24477271140341506,-21757574346970227),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(8610882487532388,12073114412778035),(-10878787173485114,-5439393586742557),(-3011570761765518,0)]),((781,139,4,0),[(16506554754733027,18864634005409174),(438602740625763297,445676978377791737),(0,14148475504056880),(-24477271140341506,-21757574346970227),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,0),(-3318891356305698,0)]),((781,139,5,0),[(16506554754733027,18864634005409174),(445676978377791737,452751216129820178),(0,14148475504056880),(-24477271140341506,-21757574346970227),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,0),(-3318891356305698,0)]),((781,139,6,0),[(16506554754733027,18864634005409174),(438602740625763297,445676978377791737),(0,14148475504056880),(-24477271140341506,-21757574346970227),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(8610882487532388,12719830598692498),(-5439393586742557,0),(-3318891356305698,0)]),((781,139,7,0),[(16506554754733027,18864634005409174),(445676978377791737,452751216129820178),(0,14148475504056880),(-24477271140341506,-21757574346970227),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(8610882487532388,11774878119118216),(-5439393586742557,0),(-2752182158203428,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0781.rows batchQueries = true := by native_decide
theorem linksP781L131S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P781L131S1O0.localLedger k = some b → Target0781.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P781L131S1O0.localLedger at h
  simp at h
theorem linksP781L131S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P781L131S2O0.localLedger k = some b → Target0781.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P781L131S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP781L131S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P781L131S3O0.localLedger k = some b → Target0781.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P781L131S3O0.localLedger at h
  simp at h
theorem linksP781L131S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P781L131S4O0.localLedger k = some b → Target0781.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P781L131S4O0.localLedger at h
  simp at h
theorem linksP781L131S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P781L131S5O0.localLedger k = some b → Target0781.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P781L131S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP781L131S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P781L131S6O0.localLedger k = some b → Target0781.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P781L131S6O0.localLedger at h
  simp at h
theorem linksP781L131S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P781L131S7O0.localLedger k = some b → Target0781.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P781L131S7O0.localLedger at h
  simp at h
theorem linksP781L131S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P781L131S8O0.localLedger k = some b → Target0781.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P781L131S8O0.localLedger at h
  simp at h
theorem linksP781L139S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P781L139S0O0.localLedger k = some b → Target0781.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P781L139S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP781L139S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P781L139S1O0.localLedger k = some b → Target0781.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P781L139S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP781L139S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P781L139S2O0.localLedger k = some b → Target0781.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P781L139S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP781L139S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P781L139S3O0.localLedger k = some b → Target0781.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P781L139S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP781L139S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P781L139S4O0.localLedger k = some b → Target0781.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P781L139S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP781L139S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P781L139S5O0.localLedger k = some b → Target0781.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P781L139S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP781L139S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P781L139S6O0.localLedger k = some b → Target0781.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P781L139S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP781L139S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P781L139S7O0.localLedger k = some b → Target0781.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P781L139S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0781Block0001
