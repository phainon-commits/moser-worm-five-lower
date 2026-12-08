import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0783Block0054
import Cloud.Route.Crop.Target0783
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0783Block0054
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((783,7177,16,0),[(14148475504056880,18864634005409174),(438602740625763297,452751216129820178),(7074237752028440,14148475504056880),(-5439393586742557,0),(8610882487532388,14643615597405813),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,4305441243766194)]),((783,7177,25,0),[(14148475504056880,18864634005409174),(424454265121706416,438602740625763297),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(1024905424190944,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,4305441243766194)]),((783,7177,26,0),[(14148475504056880,18864634005409174),(424454265121706416,438602740625763297),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(1024905424190944,8610882487532388),(-5439393586742557,0),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,4305441243766194)]),((783,7177,27,0),[(14148475504056880,18864634005409174),(424454265121706416,438602740625763297),(7074237752028440,14148475504056880),(-5439393586742557,0),(301773600951140,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,4305441243766194)]),((783,7177,28,0),[(14148475504056880,18864634005409174),(424454265121706416,438602740625763297),(7074237752028440,14148475504056880),(-5439393586742557,0),(301773600951140,8610882487532388),(-5439393586742557,0),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,4305441243766194)]),((783,7177,29,0),[(14148475504056880,18864634005409174),(438602740625763297,452751216129820178),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(553093195132863,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,4305441243766194)]),((783,7177,30,0),[(14148475504056880,18864634005409174),(438602740625763297,452751216129820178),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(1384817974315647,8610882487532388),(-5439393586742557,0),(8610882487532388,16011037427368824),(-5439393586742557,0),(0,4305441243766194)]),((783,7177,32,0),[(14148475504056880,18864634005409174),(438602740625763297,452751216129820178),(7074237752028440,14148475504056880),(-5439393586742557,0),(695968272015326,8610882487532388),(-5439393586742557,0),(8610882487532388,16011035986216943),(-5439393586742557,0),(0,4305441243766194)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0783.rows batchQueries = true := by native_decide
theorem linksP783L7177S15O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L7177S15O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L7177S15O0.localLedger at h
  simp at h
theorem linksP783L7177S16O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L7177S16O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L7177S16O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP783L7177S25O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L7177S25O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L7177S25O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP783L7177S26O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L7177S26O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L7177S26O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP783L7177S27O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L7177S27O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L7177S27O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP783L7177S28O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L7177S28O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L7177S28O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP783L7177S29O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L7177S29O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L7177S29O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP783L7177S30O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L7177S30O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L7177S30O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP783L7177S32O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L7177S32O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L7177S32O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0783Block0054
