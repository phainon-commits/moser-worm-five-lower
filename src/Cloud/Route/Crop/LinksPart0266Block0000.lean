import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0266Block0000
import Cloud.Route.Crop.Target0266
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0266Block0000
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((266,683,0,0),[(66026219018932111,75458536021636699),(141484755040568805,142369034759572360),(0,7074237752028440),(-22437498545313047,-21757574346970227),(0,1076360310941548),(-19037877553598949,-16318180760227671),(-6475957929648839,-4305441243766195),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((266,683,2,0),[(66026219018932111,75458536021636699),(141484755040568805,145021873916583025),(0,7074237752028440),(-23117422743655867,-21757574346970227),(0,1076360310941548),(-21757574346970227,-16318180760227671),(-7126409581238228,-4305441243766195),(-5439393586742557,-2719696793371279),(0,4305441243766194)]),((266,683,3,0),[(66026219018932111,75458536021636699),(141484755040568805,145021873916583025),(0,7074237752028440),(-23117422743655867,-21757574346970227),(0,1076360310941548),(-21757574346970227,-16318180760227671),(-7126409581238228,-4305441243766195),(-2719696793371279,0),(0,4305441243766194)]),((266,683,4,0),[(66026219018932111,75458536021636699),(141484755040568805,145021873916583025),(7074237752028440,14148475504056880),(-23117422743655867,-21757574346970227),(0,1076360310941548),(-21757574346970227,-16318180760227671),(-6507253983891392,-4305441243766195),(-5439393586742557,-2719696793371279),(0,2617006435243917)]),((266,683,5,0),[(66026219018932111,75458536021636699),(141484755040568805,145021873916583025),(7074237752028440,14148475504056880),(-23117422743655867,-21757574346970227),(0,1076360310941548),(-20576857346039190,-16318180760227671),(-6185462062740575,-4552331457642406),(-2719696793371279,0),(0,2036410297618657)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0266.rows batchQueries = true := by native_decide
theorem linksP266L683S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P266L683S0O0.localLedger k = some b → Target0266.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P266L683S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP266L683S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P266L683S1O0.localLedger k = some b → Target0266.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P266L683S1O0.localLedger at h
  simp at h
theorem linksP266L683S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P266L683S2O0.localLedger k = some b → Target0266.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P266L683S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP266L683S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P266L683S3O0.localLedger k = some b → Target0266.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P266L683S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP266L683S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P266L683S4O0.localLedger k = some b → Target0266.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P266L683S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP266L683S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P266L683S5O0.localLedger k = some b → Target0266.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P266L683S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP266L683S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P266L683S6O0.localLedger k = some b → Target0266.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P266L683S6O0.localLedger at h
  simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0266Block0000
