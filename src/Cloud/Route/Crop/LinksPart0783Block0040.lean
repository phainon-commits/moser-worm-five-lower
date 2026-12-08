import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0783Block0040
import Cloud.Route.Crop.Target0783
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0783Block0040
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((783,4890,9,0),[(16506554754733027,18864634005409174),(431528502873734856,438602740625763297),(7074237752028440,14148475504056880),(-18888230864316771,-16318180760227671),(9569306134312060,10763603109415485),(-16318180760227671,-13646245541624581),(12916323731298582,14304989581135855),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((783,4890,11,0),[(16506554754733027,18864634005409174),(431528502873734856,438602740625763297),(0,7074237752028440),(-16318180760227671,-10878787173485114),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(8681883717241720,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((783,4890,12,0),[(16506554754733027,18864634005409174),(431528502873734856,438602740625763297),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(8681890923001124,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((783,4890,13,0),[(16506554754733027,18864634005409174),(431528502873734856,438602740625763297),(0,7074237752028440),(-16318180760227671,-10878787173485114),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(12916323731298582,16316254660739037),(-8159090380113836,-5439393586742557),(150781956676244,4305441243766194)]),((783,4890,14,0),[(16506554754733027,18864634005409174),(431528502873734856,438602740625763297),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(12916323731298582,16316251057859335),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((783,4890,17,0),[(16506554754733027,18864634005409174),(431528502873734856,438602740625763297),(0,7074237752028440),(-16318180760227671,-10878787173485114),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(12916323731298582,16931167506948920),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((783,4890,18,0),[(16506554754733027,18864634005409174),(431528502873734856,438602740625763297),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(12916323731298582,16931163183493277),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((783,4890,23,0),[(16506554754733027,18864634005409174),(438602740625763297,445676978377791737),(0,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(12916323731298582,16352763361334293),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((783,4890,24,0),[(16506554754733027,18864634005409174),(438602740625763297,445676978377791737),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(12916323731298582,16352759758454591),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((783,4890,29,0),[(16506554754733027,18864634005409174),(438602740625763297,445676978377791737),(7074237752028440,14148475504056880),(-19270391917176624,-16318180760227671),(9438462513906109,10763603109415485),(-16318180760227671,-13242144392532060),(12916323731298582,13936886964872802),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((783,4903,1,0),[(16506554754733027,18864634005409174),(431528502873734856,438602740625763297),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(12916323731298582,16130058558320971),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((783,4948,0,0),[(16506554754733027,17685594380071100),(424454265121706416,431528502873734856),(0,7074237752028440),(-19037877553598949,-16318180760227671),(13992684042240130,14530864197710904),(-20428301248442776,-16318180760227671),(12916323731298582,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0783.rows batchQueries = true := by native_decide
theorem linksP783L4890S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L4890S8O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L4890S8O0.localLedger at h
  simp at h
theorem linksP783L4890S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L4890S9O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L4890S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP783L4890S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L4890S11O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L4890S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP783L4890S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L4890S12O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L4890S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP783L4890S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L4890S13O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L4890S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP783L4890S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L4890S14O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L4890S14O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP783L4890S17O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L4890S17O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L4890S17O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP783L4890S18O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L4890S18O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L4890S18O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP783L4890S23O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L4890S23O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L4890S23O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP783L4890S24O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L4890S24O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L4890S24O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP783L4890S29O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L4890S29O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L4890S29O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP783L4903S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L4903S0O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L4903S0O0.localLedger at h
  simp at h
theorem linksP783L4903S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L4903S1O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L4903S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP783L4948S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L4948S0O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L4948S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP783L4948S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L4948S1O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L4948S1O0.localLedger at h
  simp at h
theorem linksP783L4948S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L4948S2O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L4948S2O0.localLedger at h
  simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0783Block0040
