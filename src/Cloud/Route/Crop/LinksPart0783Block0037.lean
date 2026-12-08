import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0783Block0037
import Cloud.Route.Crop.Target0783
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0783Block0037
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((783,4796,2,0),[(16506554754733027,18864634005409174),(431528502873734856,438602740625763297),(0,7074237752028440),(-21757574346970227,-16318180760227671),(4305441243766194,6458161865649291),(-21757574346970227,-16318180760227671),(8610882487532388,12122538716528650),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((783,4796,3,0),[(16506554754733027,18864634005409174),(431528502873734856,438602740625763297),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(4305441243766194,6458161865649291),(-21757574346970227,-16318180760227671),(8610882487532388,12122533672497067),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((783,4796,6,0),[(16506554754733027,18864634005409174),(431528502873734856,438602740625763297),(0,7074237752028440),(-16318180760227671,-10878787173485114),(4305441243766194,6458161865649291),(-21757574346970227,-16318180760227671),(8610882487532388,12362256317494326),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((783,4796,7,0),[(16506554754733027,18864634005409174),(431528502873734856,438602740625763297),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(4305441243766194,6458161865649291),(-21757574346970227,-16318180760227671),(8610882487532388,12362255596918386),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((783,4796,8,0),[(16506554754733027,18864634005409174),(431528502873734856,438602740625763297),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(4305441243766194,6458161865649291),(-16318180760227671,-10878787173485114),(8610882487532388,12668624310641325),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((783,4796,9,0),[(16506554754733027,18864634005409174),(438602740625763297,445676978377791737),(0,7074237752028440),(-21757574346970227,-16318180760227671),(4305441243766194,6458161865649291),(-21757574346970227,-16318180760227671),(8610882487532388,12676476426663638),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((783,4796,10,0),[(16506554754733027,18864634005409174),(438602740625763297,445676978377791737),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(4305441243766194,6458161865649291),(-21757574346970227,-16318180760227671),(8610882487532388,12676472103207996),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((783,4796,11,0),[(16506554754733027,18864634005409174),(445676978377791737,452751216129820178),(0,7074237752028440),(-21757574346970227,-16318180760227671),(4305441243766194,6458161865649291),(-21757574346970227,-16318180760227671),(8610882487532388,12499760941893143),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((783,4796,12,0),[(16506554754733027,18864634005409174),(445676978377791737,452751216129820178),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(4305441243766194,6458161865649291),(-21757574346970227,-16318180760227671),(8610882487532388,12499754456709679),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((783,4796,13,0),[(16506554754733027,18864634005409174),(438602740625763297,445676978377791737),(0,7074237752028440),(-21757574346970227,-16318180760227671),(4305441243766194,6458161865649291),(-16318180760227671,-10878787173485114),(8610882487532388,12126021980624443),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((783,4796,14,0),[(16506554754733027,18864634005409174),(438602740625763297,445676978377791737),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(4305441243766194,6458161865649291),(-16318180760227671,-10878787173485114),(8610882487532388,12126014054289099),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((783,4796,15,0),[(16506554754733027,18864634005409174),(445676978377791737,452751216129820178),(0,7074237752028440),(-21757574346970227,-16318180760227671),(4305441243766194,6458161865649291),(-16318180760227671,-10878787173485114),(8610882487532388,11264397623371562),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((783,4796,16,0),[(16506554754733027,18864634005409174),(445676978377791737,452751216129820178),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(4305441243766194,6458161865649291),(-16318180760227671,-10878787173485114),(8610882487532388,11264394020491860),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((783,4796,19,0),[(16506554754733027,18864634005409174),(445676978377791737,452751216129820178),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(4305441243766194,6458161865649291),(-16318180760227671,-10878787173485114),(8610882487532388,11529108400829294),(-8159090380113836,-5439393586742557),(0,4305441243766194)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0783.rows batchQueries = true := by native_decide
theorem linksP783L4796S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L4796S2O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L4796S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP783L4796S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L4796S3O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L4796S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP783L4796S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L4796S4O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L4796S4O0.localLedger at h
  simp at h
theorem linksP783L4796S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L4796S5O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L4796S5O0.localLedger at h
  simp at h
theorem linksP783L4796S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L4796S6O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L4796S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP783L4796S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L4796S7O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L4796S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP783L4796S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L4796S8O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L4796S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP783L4796S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L4796S9O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L4796S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP783L4796S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L4796S10O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L4796S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP783L4796S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L4796S11O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L4796S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP783L4796S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L4796S12O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L4796S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP783L4796S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L4796S13O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L4796S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP783L4796S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L4796S14O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L4796S14O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP783L4796S15O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L4796S15O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L4796S15O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP783L4796S16O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L4796S16O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L4796S16O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP783L4796S19O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L4796S19O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L4796S19O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0783Block0037
