import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0006Block0000
import Cloud.Route.Crop.Target0006
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0006Block0000
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((6,27,1,0),[(9432317002704587,18864634005409174),(0,14148475504056880),(0,14148475504056880),(-27196967933712784,-21757574346970227),(-8245582911677411,-4305441243766195),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,8610882487532388)]),((6,32,0,0),[(16506554754733027,17685594380071100),(7074237752028440,14148475504056880),(0,14148475504056880),(-27196967933712784,-21757574346970227),(-3229080932824647,-2690900777353873),(-21757574346970227,-16318180760227671),(0,3535398485655818),(-10878787173485114,-5439393586742557),(0,4305441243766194)]),((6,32,1,0),[(16506554754733027,17685594380071100),(7074237752028440,14148475504056880),(0,14148475504056880),(-27196967933712784,-21757574346970227),(-3767261088295421,-3229080932824647),(-21757574346970227,-16318180760227671),(0,3133840249056896),(-10878787173485114,-5439393586742557),(0,4305441243766194)]),((6,32,2,0),[(16506554754733027,17685594380071100),(7074237752028440,14148475504056880),(0,14148475504056880),(-27196967933712784,-21757574346970227),(-4305441243766195,-3767261088295421),(-21757574346970227,-16318180760227671),(0,2667342267559112),(-10878787173485114,-5439393586742557),(0,4305441243766194)]),((6,32,3,0),[(16506554754733027,17685594380071100),(0,7074237752028440),(0,14148475504056880),(-27196967933712784,-21757574346970227),(-2690900777353873,-2152720621883098),(-21757574346970227,-16318180760227671),(0,4275786661515826),(-10878787173485114,-5439393586742557),(0,4305441243766194)]),((6,32,5,0),[(16506554754733027,18864634005409174),(14148475504056880,28296951008113761),(0,14148475504056880),(-27196967933712784,-21757574346970227),(-4305441243766195,-2152720621883098),(-21757574346970227,-16318180760227671),(0,3949342702093920),(-10878787173485114,-5439393586742557),(0,4305441243766194)]),((6,32,6,0),[(16506554754733027,18864634005409174),(14148475504056880,28296951008113761),(0,14148475504056880),(-27196967933712784,-21757574346970227),(-4305441243766195,-2152720621883098),(-21757574346970227,-16318180760227671),(0,4002572367385678),(-5439393586742557,0),(0,4305441243766194)]),((6,75,0,0),[(16506554754733027,17685594380071100),(0,7074237752028440),(0,14148475504056880),(-21757574346970227,-16318180760227671),(-538180155470775,0),(-21757574346970227,-16318180760227671),(427285679974224,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194)]),((6,75,1,0),[(16506554754733027,17685594380071100),(0,7074237752028440),(0,14148475504056880),(-21757574346970227,-16318180760227671),(-1076360310941549,-538180155470775),(-21757574346970227,-16318180760227671),(78607629335975,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0006.rows batchQueries = true := by native_decide
theorem linksP6L27S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P6L27S1O0.localLedger k = some b → Target0006.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P6L27S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP6L32S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P6L32S0O0.localLedger k = some b → Target0006.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P6L32S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP6L32S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P6L32S1O0.localLedger k = some b → Target0006.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P6L32S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP6L32S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P6L32S2O0.localLedger k = some b → Target0006.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P6L32S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP6L32S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P6L32S3O0.localLedger k = some b → Target0006.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P6L32S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP6L32S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P6L32S5O0.localLedger k = some b → Target0006.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P6L32S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP6L32S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P6L32S6O0.localLedger k = some b → Target0006.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P6L32S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP6L75S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P6L75S0O0.localLedger k = some b → Target0006.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P6L75S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP6L75S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P6L75S1O0.localLedger k = some b → Target0006.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P6L75S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0006Block0000
