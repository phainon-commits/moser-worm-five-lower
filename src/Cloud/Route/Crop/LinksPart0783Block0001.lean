import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0783Block0001
import Cloud.Route.Crop.Target0783
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0783Block0001
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((783,219,3,0),[(14148475504056880,16506554754733027),(438602740625763297,445676978377791737),(7074237752028440,14148475504056880),(-23117422743655867,-21757574346970227),(8610882487532388,9674884921096433),(-21757574346970227,-19037877553598949),(9222969955480044,10763603109415485),(-5439393586742557,-2719696793371279),(0,3480280911400267)]),((783,219,5,0),[(14148475504056880,16506554754733027),(438602740625763297,445676978377791737),(7074237752028440,14148475504056880),(-23117422743655867,-21757574346970227),(8610882487532388,9674884921096433),(-21757574346970227,-19037877553598949),(9222969955480044,10763603109415485),(-2719696793371279,0),(0,2251036723764387)]),((783,219,6,0),[(14148475504056880,16506554754733027),(438602740625763297,445676978377791737),(7074237752028440,14148475504056880),(-23117422743655867,-21757574346970227),(8610882487532388,9687242798473936),(-21757574346970227,-19037877553598949),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,3363685239063436)]),((783,238,0,0),[(16506554754733027,17685594380071100),(438602740625763297,445676978377791737),(7074237752028440,14148475504056880),(-24477271140341506,-21757574346970227),(10225422953944710,10763603109415485),(-21757574346970227,-16318180760227671),(10088458040925238,12916323731298582),(-10878787173485114,-5439393586742557),(0,4305441243766194)]),((783,238,1,0),[(16506554754733027,17685594380071100),(438602740625763297,445676978377791737),(7074237752028440,14148475504056880),(-24477271140341506,-21757574346970227),(9687242798473936,10225422953944710),(-21757574346970227,-16318180760227671),(9731600012211804,12916323731298582),(-10878787173485114,-5439393586742557),(0,4305441243766194)]),((783,238,2,0),[(16506554754733027,17685594380071100),(438602740625763297,445676978377791737),(7074237752028440,14148475504056880),(-24477271140341506,-21757574346970227),(9149062643003162,9687242798473936),(-21757574346970227,-16318180760227671),(9374811879364587,12916323731298582),(-10878787173485114,-5439393586742557),(0,4305441243766194)]),((783,238,3,0),[(16506554754733027,17685594380071100),(438602740625763297,445676978377791737),(7074237752028440,14148475504056880),(-24477271140341506,-21757574346970227),(8610882487532388,9149062643003162),(-21757574346970227,-16318180760227671),(9017276509267196,12665868107669374),(-10878787173485114,-5439393586742557),(0,4305441243766194)]),((783,238,4,0),[(16506554754733027,17685594380071100),(438602740625763297,445676978377791737),(0,7074237752028440),(-24477271140341506,-21757574346970227),(10225422953944710,10763603109415485),(-21757574346970227,-16318180760227671),(10180620424275689,12916323731298582),(-9729565826332114,-5439393586742557),(1095312178749463,4305441243766194)]),((783,238,5,0),[(16506554754733027,17685594380071100),(438602740625763297,445676978377791737),(0,7074237752028440),(-24477271140341506,-21757574346970227),(9687242798473936,10225422953944710),(-21757574346970227,-16318180760227671),(9801256647216388,12916323731298582),(-9775338971792827,-5439393586742557),(942523418079262,4305441243766194)]),((783,238,6,0),[(16506554754733027,17685594380071100),(438602740625763297,445676978377791737),(0,7074237752028440),(-24477271140341506,-21757574346970227),(9149062643003162,9687242798473936),(-21757574346970227,-16318180760227671),(9421815768531467,12700026289547114),(-9821842060681145,-5439393586742557),(788962200000974,4305441243766194)]),((783,238,7,0),[(16506554754733027,17685594380071100),(438602740625763297,445676978377791737),(0,7074237752028440),(-24477271140341506,-21757574346970227),(8610882487532388,9149062643003162),(-21757574346970227,-16318180760227671),(9054626121984875,12215983004477035),(-9865218570564156,-5439393586742557),(647199692370457,4305441243766194)]),((783,238,9,0),[(16506554754733027,18864634005409174),(438602740625763297,445676978377791737),(0,14148475504056880),(-24477271140341506,-21757574346970227),(8847182396812846,10763603109415485),(-21757574346970227,-16776674584179720),(12916323731298582,14116392519684446),(-10878787173485114,-5439393586742557),(0,4305441243766194)]),((783,238,12,0),[(16506554754733027,18864634005409174),(438602740625763297,445676978377791737),(0,14148475504056880),(-24477271140341506,-21757574346970227),(8847282556868558,10763603109415485),(-21757574346970227,-16776729347951189),(12916323731298582,14116311815179124),(-5439393586742557,0),(4305441243766194,7568223513322379)]),((783,247,0,0),[(9432317002704587,11790396253380733),(437718460906759741,438602740625763297),(0,7074237752028440),(-22437498545313047,-21757574346970227),(10763603109415485,11839963420357033),(-21757574346970227,-16318180760227671),(12916323731298582,15138991380290237),(-8159090380113836,-5439393586742557),(1084715388970246,4305441243766194)]),((783,247,2,0),[(9432317002704587,11790396253380733),(435065621749749076,438602740625763297),(7074237752028440,14148475504056880),(-23117422743655867,-21757574346970227),(10763603109415485,11839963420357033),(-21757574346970227,-16318180760227671),(12916323731298582,15154235164308961),(-10878787173485114,-5439393586742557),(0,4305441243766194)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0783.rows batchQueries = true := by native_decide
theorem linksP783L219S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L219S3O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L219S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP783L219S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L219S5O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L219S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP783L219S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L219S6O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L219S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP783L238S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L238S0O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L238S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP783L238S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L238S1O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L238S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP783L238S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L238S2O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L238S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP783L238S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L238S3O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L238S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP783L238S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L238S4O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L238S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP783L238S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L238S5O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L238S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP783L238S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L238S6O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L238S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP783L238S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L238S7O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L238S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP783L238S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L238S9O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L238S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP783L238S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L238S12O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L238S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP783L247S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L247S0O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L247S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP783L247S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L247S1O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L247S1O0.localLedger at h
  simp at h
theorem linksP783L247S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P783L247S2O0.localLedger k = some b → Target0783.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P783L247S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0783Block0001
