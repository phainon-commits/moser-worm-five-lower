import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0783Block0038
import Cloud.Route.Crop.Target0783
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0783Block0038
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((783,4807,2,0),[(16506554754733027,18864634005409174),(438602740625763297,445676978377791737),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(4305441243766194,6458161865649291),(-10878787173485114,-5439393586742557),(8610882487532388,11219856662768898),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((783,4815,0,0),[(16506554754733027,17685594380071100),(431528502873734856,438602740625763297),(0,7074237752028440),(-19037877553598949,-16318180760227671),(8072702332061613,8610882487532388),(-21757574346970227,-16318180760227671),(8902361940599270,12916323731298582),(-8159090380113836,-5439393586742557),(365587085655188,4305441243766194)]),((783,4815,1,0),[(16506554754733027,17685594380071100),(431528502873734856,438602740625763297),(0,7074237752028440),(-19037877553598949,-16318180760227671),(7534522176590839,8072702332061613),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(239029450942614,4305441243766194)]),((783,4815,2,0),[(16506554754733027,17685594380071100),(431528502873734856,438602740625763297),(0,7074237752028440),(-19037877553598949,-16318180760227671),(6996342021120065,7534522176590839),(-21757574346970227,-16318180760227671),(8610882487532388,12591044943172271),(-8159090380113836,-5439393586742557),(112471816230040,4305441243766194)]),((783,4815,3,0),[(16506554754733027,17685594380071100),(431528502873734856,438602740625763297),(0,7074237752028440),(-19037877553598949,-16318180760227671),(6458161865649291,6996342021120065),(-21757574346970227,-16318180760227671),(8610882487532388,12060466863872498),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((783,4815,4,0),[(16506554754733027,17685594380071100),(431528502873734856,438602740625763297),(0,7074237752028440),(-21757574346970227,-19037877553598949),(8072702332061613,8610882487532388),(-21757574346970227,-16318180760227671),(9136746559030199,12598648460495153),(-8159090380113836,-5439393586742557),(494745999512532,4305441243766194)]),((783,4815,5,0),[(16506554754733027,17685594380071100),(431528502873734856,438602740625763297),(0,7074237752028440),(-21757574346970227,-19037877553598949),(7534522176590839,8072702332061613),(-21757574346970227,-16318180760227671),(8754903280160054,12131960967525049),(-8159090380113836,-5439393586742557),(373597007808444,4305441243766194)]),((783,4815,6,0),[(16506554754733027,17685594380071100),(431528502873734856,438602740625763297),(0,7074237752028440),(-21757574346970227,-19037877553598949),(6996342021120065,7534522176590839),(-21757574346970227,-16318180760227671),(8610882487532388,11664298535307612),(-8159090380113836,-5439393586742557),(250644414525588,4305441243766194)]),((783,4815,7,0),[(16506554754733027,17685594380071100),(431528502873734856,438602740625763297),(0,7074237752028440),(-21757574346970227,-19037877553598949),(6458161865649291,6996342021120065),(-21757574346970227,-16318180760227671),(8610882487532388,11192456762635976),(-8159090380113836,-5439393586742557),(129496143397441,4305441243766194)]),((783,4815,9,0),[(16506554754733027,18864634005409174),(431528502873734856,438602740625763297),(0,7074237752028440),(-21757574346970227,-16318180760227671),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12640926092069086),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((783,4815,10,0),[(16506554754733027,18864634005409174),(431528502873734856,438602740625763297),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12640920327461563),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((783,4823,1,0),[(16506554754733027,18864634005409174),(445676978377791737,452751216129820178),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12862952112546571),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((783,4848,1,0),[(14148475504056880,16506554754733027),(431528502873734856,438602740625763297),(7074237752028440,10611356628042660),(-21757574346970227,-19037877553598949),(8610882487532388,10763603109415485),(-19037877553598949,-16318180760227671),(9024773381350902,12916323731298582),(-6799241983428197,-5439393586742557),(0,4305441243766194)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0783.rows batchQueries = true := by native_decide
theorem linksP783L4807S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L4807S0O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L4807S0O0.localLedger at h
  simp at h
theorem linksP783L4807S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L4807S1O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L4807S1O0.localLedger at h
  simp at h
theorem linksP783L4807S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L4807S2O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L4807S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP783L4815S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L4815S0O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L4815S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP783L4815S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L4815S1O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L4815S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP783L4815S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L4815S2O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L4815S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP783L4815S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L4815S3O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L4815S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP783L4815S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L4815S4O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L4815S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP783L4815S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L4815S5O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L4815S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP783L4815S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L4815S6O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L4815S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP783L4815S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L4815S7O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L4815S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP783L4815S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L4815S9O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L4815S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP783L4815S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L4815S10O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L4815S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP783L4823S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L4823S0O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L4823S0O0.localLedger at h
  simp at h
theorem linksP783L4823S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L4823S1O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L4823S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP783L4848S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L4848S1O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L4848S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0783Block0038
