import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0878Block0002
import Cloud.Route.Crop.Target0878
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0878Block0002
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((878,1267,3,0),[(11790396253380733,14148475504056880),(382008838609535774,389083076361564214),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(6458161865649291,8610882487532388),(0,2719696793371278),(5131835202142051,8610882487532388),(-1359848396685640,0),(0,2152720621883097)]),((878,1267,4,0),[(11790396253380733,14148475504056880),(382008838609535774,389083076361564214),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(6458161865649291,8610882487532388),(2719696793371278,5439393586742556),(5089076225839945,8610882487532388),(-1359848396685640,0),(0,2152720621883097)]),((878,1274,0,0),[(11790396253380733,12969435878718806),(374934600857507334,382008838609535774),(0,7074237752028440),(13598483966856391,14958332363542030),(4305441243766194,5381801554707742),(0,2719696793371278),(5538789831958474,8610882487532388),(-1359848396685640,0),(538180155470774,1076360310941548)]),((878,1274,1,0),[(11790396253380733,14148475504056880),(374934600857507334,382008838609535774),(0,7074237752028440),(13598483966856391,14958332363542030),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(4852128518789086,8610882487532388),(-1359848396685640,0),(0,1076360310941548)]),((878,1274,2,0),[(11790396253380733,14148475504056880),(374934600857507334,382008838609535774),(7074237752028440,14148475504056880),(13598483966856391,14958332363542030),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(5049679456875648,8610882487532388),(-1359848396685640,0),(0,1076360310941548)]),((878,1274,4,0),[(11790396253380733,14148475504056880),(367860363105478894,374934600857507334),(7074237752028440,14148475504056880),(13598483966856391,14958332363542030),(4305441243766194,8610882487532388),(5439393586742556,8159090380113834),(4660786783580772,8610882487532388),(-1359848396685640,0),(0,1076360310941548)]),((878,1274,5,0),[(11790396253380733,14148475504056880),(374934600857507334,382008838609535774),(7074237752028440,14148475504056880),(13598483966856391,14958332363542030),(4305441243766194,8554694858005374),(5439393586742556,8159090380113834),(5672172761978321,8610882487532388),(-1359848396685640,0),(0,1076360310941548)]),((878,1274,6,0),[(11790396253380733,14148475504056880),(382008838609535774,389083076361564214),(0,7074237752028440),(13598483966856391,14958332363542030),(4305441243766194,8610882487532388),(0,2719696793371278),(5518762864847513,8610882487532388),(-1359848396685640,0),(0,1076360310941548)]),((878,1274,7,0),[(11790396253380733,14148475504056880),(382008838609535774,389083076361564214),(0,7074237752028440),(13598483966856391,14958332363542030),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(5397811310951089,8610882487532388),(-1359848396685640,0),(0,1076360310941548)]),((878,1274,8,0),[(11790396253380733,14148475504056880),(382008838609535774,389083076361564214),(7074237752028440,14148475504056880),(13598483966856391,14958332363542030),(4305441243766194,8610882487532388),(0,2719696793371278),(5630857819860734,8610882487532388),(-1359848396685640,0),(0,1076360310941548)]),((878,1274,9,0),[(11790396253380733,14148475504056880),(382008838609535774,389083076361564214),(7074237752028440,14148475504056880),(13598483966856391,14958332363542030),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(5712630939302796,8610882487532388),(-1359848396685640,0),(0,1076360310941548)]),((878,1274,10,0),[(11790396253380733,14148475504056880),(389083076361564214,396157314113592655),(0,7074237752028440),(13598483966856391,14958332363542030),(4305441243766194,7984986622839245),(0,2719696793371278),(7133217582722930,8610882487532388),(-1359848396685640,0),(0,1076360310941548)]),((878,1274,11,0),[(11790396253380733,14148475504056880),(389083076361564214,396157314113592655),(0,7074237752028440),(13598483966856391,14958332363542030),(4305441243766194,8539747951274087),(2719696793371278,5439393586742556),(5787820156377612,8610882487532388),(-1359848396685640,0),(0,1076360310941548)]),((878,1274,12,0),[(11790396253380733,14148475504056880),(389083076361564214,396157314113592655),(7074237752028440,14148475504056880),(13598483966856391,14958332363542030),(4372049121967033,7627246609174786),(0,2719696793371278),(7586054885543004,8610882487532388),(-1359848396685640,0),(0,1076360310941548)]),((878,1274,13,0),[(11790396253380733,14148475504056880),(389083076361564214,396157314113592655),(7074237752028440,14148475504056880),(13598483966856391,14958332363542030),(4305441243766194,8266809637729104),(2719696793371278,5439393586742556),(6223179169187846,8610882487532388),(-1359848396685640,0),(0,1076360310941548)]),((878,1274,14,0),[(11790396253380733,14148475504056880),(382008838609535774,389083076361564214),(7074237752028440,14148475504056880),(13598483966856391,14958332363542030),(4305441243766194,7964924347507205),(5439393586742556,8159090380113834),(6288369674513960,8610882487532388),(-1359848396685640,0),(0,1076360310941548)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0878.rows batchQueries = true := by native_decide
theorem linksP878L1267S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P878L1267S3O0.localLedger k = some b → Target0878.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P878L1267S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP878L1267S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P878L1267S4O0.localLedger k = some b → Target0878.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P878L1267S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP878L1274S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P878L1274S0O0.localLedger k = some b → Target0878.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P878L1274S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP878L1274S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P878L1274S1O0.localLedger k = some b → Target0878.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P878L1274S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP878L1274S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P878L1274S2O0.localLedger k = some b → Target0878.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P878L1274S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP878L1274S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P878L1274S4O0.localLedger k = some b → Target0878.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P878L1274S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP878L1274S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P878L1274S5O0.localLedger k = some b → Target0878.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P878L1274S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP878L1274S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P878L1274S6O0.localLedger k = some b → Target0878.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P878L1274S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP878L1274S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P878L1274S7O0.localLedger k = some b → Target0878.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P878L1274S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP878L1274S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P878L1274S8O0.localLedger k = some b → Target0878.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P878L1274S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP878L1274S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P878L1274S9O0.localLedger k = some b → Target0878.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P878L1274S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP878L1274S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P878L1274S10O0.localLedger k = some b → Target0878.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P878L1274S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP878L1274S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P878L1274S11O0.localLedger k = some b → Target0878.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P878L1274S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP878L1274S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P878L1274S12O0.localLedger k = some b → Target0878.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P878L1274S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP878L1274S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P878L1274S13O0.localLedger k = some b → Target0878.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P878L1274S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP878L1274S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P878L1274S14O0.localLedger k = some b → Target0878.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P878L1274S14O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0878Block0002
