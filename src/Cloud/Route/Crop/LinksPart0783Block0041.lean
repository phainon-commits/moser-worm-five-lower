import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0783Block0041
import Cloud.Route.Crop.Target0783
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0783Block0041
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((783,4948,3,0),[(16506554754733027,17685594380071100),(424454265121706416,431528502873734856),(0,7074237752028440),(-21757574346970227,-19037877553598949),(13992684042240130,14530864197710904),(-20845304309747788,-16318180760227671),(12916323731298582,16346628377777904),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((783,4948,9,0),[(16506554754733027,18864634005409174),(424454265121706416,431528502873734856),(0,7074237752028440),(-21757574346970227,-16318180760227671),(12916323731298582,15069044353181679),(-16318180760227671,-11235674745812103),(12916323731298582,16105133115967311),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((783,4948,10,0),[(16506554754733027,18864634005409174),(424454265121706416,431528502873734856),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(12916323731298582,15069044353181679),(-16318180760227671,-11235680510419626),(12916323731298582,16105131674815431),(-8159090380113836,-5439393586742557),(83077361894148,4305441243766194)]),((783,4948,15,0),[(16506554754733027,18864634005409174),(431528502873734856,438602740625763297),(0,7074237752028440),(-16318180760227671,-11118712300321619),(12916323731298582,15069044353181679),(-21529785880697529,-16318180760227671),(12916323731298582,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((783,4948,16,0),[(16506554754733027,18864634005409174),(431528502873734856,438602740625763297),(7074237752028440,14148475504056880),(-16318180760227671,-11118716623777261),(12916323731298582,15069044353181679),(-21529780836665947,-16318180760227671),(12916323731298582,17221764975064777),(-8159090380113836,-5439393586742557),(371777553558987,4305441243766194)]),((783,4948,21,0),[(16506554754733027,18864634005409174),(438602740625763297,445676978377791737),(0,7074237752028440),(-21757574346970227,-16318180760227671),(12916323731298582,15069044353181679),(-21757574346970227,-16318180760227671),(8649395830393780,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((783,4948,22,0),[(16506554754733027,18864634005409174),(438602740625763297,445676978377791737),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(12916323731298582,15069044353181679),(-21757574346970227,-16318180760227671),(8649403756729124,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((783,4948,34,0),[(16506554754733027,18864634005409174),(445676978377791737,452751216129820178),(0,7074237752028440),(-21757574346970227,-16318180760227671),(12916323731298582,15069044353181679),(-16318180760227671,-10878787173485114),(12916323731298582,16319182360784798),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((783,4948,35,0),[(16506554754733027,18864634005409174),(445676978377791737,452751216129820178),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(12916323731298582,15069044353181679),(-16318180760227671,-10878787173485114),(12916323731298582,16319177316753215),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((783,4948,36,0),[(16506554754733027,18864634005409174),(438602740625763297,445676978377791737),(0,7074237752028440),(-16318180760227671,-12628588390817911),(12916323731298582,14823346692486796),(-20040962136875358,-16318180760227671),(12916323731298582,17196977162715730),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((783,4948,37,0),[(16506554754733027,18864634005409174),(438602740625763297,445676978377791737),(7074237752028440,14148475504056880),(-16318180760227671,-12628596317153255),(12916323731298582,14823343089607094),(-20040952048812193,-16318180760227671),(12916323731298582,17196972118684147),(-8159090380113836,-5439393586742557),(1241911192091807,4305441243766194)]),((783,4963,0,0),[(16506554754733027,17685594380071100),(438602740625763297,445676978377791737),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(13992684042240130,14530864197710904),(-10878787173485114,-7252751043168687),(12916323731298582,15182900395793189),(-8159090380113836,-5439393586742557),(1029581241468066,4305441243766194)]),((783,4963,1,0),[(16506554754733027,17685594380071100),(438602740625763297,445676978377791737),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(13454503886769356,13992684042240130),(-10878787173485114,-7071802174748464),(12916323731298582,15260862389086585),(-8159090380113836,-5439393586742557),(859851740439547,4305441243766194)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0783.rows batchQueries = true := by native_decide
theorem linksP783L4948S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L4948S3O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L4948S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP783L4948S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L4948S4O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L4948S4O0.localLedger at h
  simp at h
theorem linksP783L4948S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L4948S5O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L4948S5O0.localLedger at h
  simp at h
theorem linksP783L4948S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L4948S9O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L4948S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP783L4948S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L4948S10O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L4948S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP783L4948S15O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L4948S15O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L4948S15O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP783L4948S16O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L4948S16O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L4948S16O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP783L4948S21O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L4948S21O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L4948S21O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP783L4948S22O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L4948S22O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L4948S22O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP783L4948S34O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L4948S34O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L4948S34O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP783L4948S35O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L4948S35O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L4948S35O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP783L4948S36O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L4948S36O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L4948S36O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP783L4948S37O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L4948S37O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L4948S37O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP783L4948S38O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L4948S38O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L4948S38O0.localLedger at h
  simp at h
theorem linksP783L4963S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L4963S0O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L4963S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP783L4963S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L4963S1O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L4963S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0783Block0041
