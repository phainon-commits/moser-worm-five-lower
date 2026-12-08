import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0783Block0053
import Cloud.Route.Crop.Target0783
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0783Block0053
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((783,6706,29,0),[(9432317002704587,14148475504056880),(438602740625763297,452751216129820178),(0,3537118876014220),(-5439393586742557,0),(8610882487532388,14653852099214841),(-5439393586742557,0),(8610882487532388,17221764975064777),(-5439393586742557,0),(2152720621883097,4305441243766194)]),((783,6764,2,0),[(9432317002704587,14148475504056880),(431528502873734856,438602740625763297),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(12916323731298582,14837545641391969),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]),((783,6764,3,0),[(9432317002704587,14148475504056880),(431528502873734856,438602740625763297),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(8610882487532388,10763603109415485),(-8159090380113836,-5439393586742557),(12916323731298582,14597606103036656),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]),((783,6764,4,0),[(9432317002704587,14148475504056880),(438602740625763297,445676978377791737),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(12916323731298582,15163711458500889),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]),((783,7177,4,0),[(14148475504056880,18864634005409174),(424454265121706416,438602740625763297),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(1024821116805920,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,16260673035577881),(-5439393586742557,0),(0,4305441243766194)]),((783,7177,5,0),[(14148475504056880,18864634005409174),(424454265121706416,438602740625763297),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(1024905424190944,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,16967992540382003),(-5439393586742557,0),(0,4305441243766194)]),((783,7177,6,0),[(14148475504056880,18864634005409174),(424454265121706416,438602740625763297),(7074237752028440,14148475504056880),(-5439393586742557,0),(301773600951140,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,16967991099230122),(-5439393586742557,0),(0,4305441243766194)]),((783,7177,9,0),[(14148475504056880,18864634005409174),(424454265121706416,438602740625763297),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(8610882487532388,15440125830382261),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,4305441243766194)]),((783,7177,12,0),[(14148475504056880,18864634005409174),(424454265121706416,438602740625763297),(7074237752028440,14148475504056880),(-5439393586742557,0),(8610882487532388,16397376379530995),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,4305441243766194)]),((783,7177,13,0),[(14148475504056880,18864634005409174),(438602740625763297,452751216129820178),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(8610882487532388,13758177646475278),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,4305441243766194)]),((783,7177,14,0),[(14148475504056880,18864634005409174),(438602740625763297,452751216129820178),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(8610882487532388,17212528632660996),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,4305441243766194)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0783.rows batchQueries = true := by native_decide
theorem linksP783L6706S29O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L6706S29O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L6706S29O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP783L6764S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L6764S0O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L6764S0O0.localLedger at h
  simp at h
theorem linksP783L6764S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L6764S1O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L6764S1O0.localLedger at h
  simp at h
theorem linksP783L6764S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L6764S2O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L6764S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP783L6764S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L6764S3O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L6764S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP783L6764S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L6764S4O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L6764S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP783L7177S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L7177S0O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L7177S0O0.localLedger at h
  simp at h
theorem linksP783L7177S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L7177S4O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L7177S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP783L7177S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L7177S5O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L7177S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP783L7177S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L7177S6O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L7177S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP783L7177S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L7177S7O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L7177S7O0.localLedger at h
  simp at h
theorem linksP783L7177S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L7177S9O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L7177S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP783L7177S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L7177S11O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L7177S11O0.localLedger at h
  simp at h
theorem linksP783L7177S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L7177S12O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L7177S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP783L7177S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L7177S13O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L7177S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP783L7177S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L7177S14O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L7177S14O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0783Block0053
