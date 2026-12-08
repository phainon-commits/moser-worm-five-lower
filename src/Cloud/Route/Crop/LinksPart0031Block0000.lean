import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0031Block0000
import Cloud.Route.Crop.Target0031
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0031Block0000
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((31,77,0,0),[(0,9432317002704587),(82238013867330617,83122293586334172),(7074237752028440,14148475504056880),(-8145625337803938,-5439393586742557),(5632989283492376,7574465142117945),(-2719696793371279,0),(11301783264886259,11839963420357033),(0,2719696793371278),(0,2747684323183580)]),((31,77,1,0),[(0,9432317002704587),(82238013867330617,83122293586334172),(7074237752028440,14148475504056880),(-8159090380113836,-5439393586742557),(4664368046004457,8610882487532388),(-5439393586742557,-2719696793371279),(11301783264886259,11839963420357033),(0,2719696793371278),(0,3143630714358829)]),((31,106,2,0),[(0,18864634005409174),(81353734148327062,83122293586334172),(0,14148475504056880),(-5439393586742557,0),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(12916323731298582,13307737699808846),(0,5439393586742556),(4305441243766194,7705761284214453)]),((31,109,0,0),[(0,9432317002704587),(82238013867330617,83122293586334172),(0,14148475504056880),(-10878787173485114,-5439393586742557),(8610882487532388,11340641043047153),(-5439393586742557,0),(13454503886769356,13992684042240130),(0,5439393586742556),(0,4305441243766194)]),((31,109,1,0),[(0,9432317002704587),(82238013867330617,83122293586334172),(0,14148475504056880),(-10878787173485114,-5439393586742557),(8610882487532388,11051076160253859),(-5439393586742557,0),(12916323731298582,13454503886769356),(0,5439393586742556),(0,4305441243766194)]),((31,109,2,0),[(0,18864634005409174),(81353734148327062,83122293586334172),(0,14148475504056880),(-10878787173485114,-5439393586742557),(8610882487532388,11413010646467265),(-5439393586742557,0),(12916323731298582,15069044353181679),(0,5439393586742556),(4305441243766194,8610882487532388)]),((31,109,4,0),[(0,18864634005409174),(81353734148327062,83122293586334172),(0,14148475504056880),(-5439393586742557,0),(8610882487532388,11762685974206999),(-5439393586742557,0),(12916323731298582,15069044353181679),(0,5439393586742556),(4305441243766194,8610882487532388)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0031.rows batchQueries = true := by native_decide
theorem linksP31L77S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P31L77S0O0.localLedger k = some b → Target0031.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P31L77S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP31L77S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P31L77S1O0.localLedger k = some b → Target0031.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P31L77S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP31L106S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P31L106S0O0.localLedger k = some b → Target0031.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P31L106S0O0.localLedger at h
  simp at h
theorem linksP31L106S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P31L106S2O0.localLedger k = some b → Target0031.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P31L106S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP31L106S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P31L106S3O0.localLedger k = some b → Target0031.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P31L106S3O0.localLedger at h
  simp at h
theorem linksP31L109S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P31L109S0O0.localLedger k = some b → Target0031.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P31L109S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP31L109S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P31L109S1O0.localLedger k = some b → Target0031.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P31L109S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP31L109S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P31L109S2O0.localLedger k = some b → Target0031.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P31L109S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP31L109S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P31L109S4O0.localLedger k = some b → Target0031.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P31L109S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0031Block0000
