import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0878Block0003
import Cloud.Route.Crop.Target0878
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0878Block0003
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((878,1319,0,0),[(11790396253380733,12379916066049769),(385545957485549994,389083076361564214),(7074237752028440,14148475504056880),(14958332363542030,16318180760227669),(5633008018466826,6458161865649291),(263500209877894,2719696793371278),(8693781867169262,10070312497594608),(-339962099171410,0),(1076360310941548,2152720621883097)]),((878,1330,1,0),[(11790396253380733,14148475504056880),(382008838609535774,385545957485549994),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(7534522176590839,8610882487532388),(2719696793371278,4079545190056917),(10763603109415485,12626009449527294),(-679924198342820,0),(2152720621883097,3229080932824645)]),((878,1359,1,0),[(16506554754733027,17685594380071100),(374934600857507334,382008838609535774),(0,7074237752028440),(13598483966856391,16318180760227669),(6458161865649291,7534522176590839),(0,5439393586742556),(8610882487532388,12600730204386909),(-2719696793371279,0),(0,4305441243766194)]),((878,1359,2,0),[(16506554754733027,17685594380071100),(374934600857507334,382008838609535774),(0,7074237752028440),(13598483966856391,16318180760227669),(5381801554707742,6458161865649291),(0,5439393586742556),(8610882487532388,11138275937102917),(-2719696793371279,0),(0,4305441243766194)]),((878,1359,3,0),[(16506554754733027,17685594380071100),(374934600857507334,382008838609535774),(0,7074237752028440),(10878787173485113,13598483966856391),(7534522176590839,8610882487532388),(0,5439393586742556),(8610882487532388,12799462887015693),(-2719696793371279,0),(0,4305441243766194)]),((878,1359,4,0),[(16506554754733027,17685594380071100),(374934600857507334,382008838609535774),(0,7074237752028440),(10878787173485113,13598483966856391),(6458161865649291,7534522176590839),(0,5439393586742556),(8610882487532388,11869194303954460),(-2719696793371279,0),(0,4305441243766194)]),((878,1377,12,0),[(16506554754733027,18864634005409174),(382008838609535774,389083076361564214),(0,7074237752028440),(10878787173485113,16318180760227669),(12916323731298582,14610196726442903),(0,5439393586742556),(12916323731298582,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]),((878,1377,13,0),[(16506554754733027,18864634005409174),(382008838609535774,389083076361564214),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(12916323731298582,14610196726442903),(0,5439393586742556),(12916323731298582,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]),((878,1377,14,0),[(16506554754733027,18864634005409174),(389083076361564214,396157314113592655),(0,7074237752028440),(10878787173485113,16318180760227669),(12916323731298582,14610196726442903),(0,5439393586742556),(12916323731298582,16637597663078997),(-2719696793371279,0),(0,4305441243766194)]),((878,1377,15,0),[(16506554754733027,18864634005409174),(389083076361564214,396157314113592655),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(12916323731298582,14610196726442903),(0,5439393586742556),(12916323731298582,16637597663078997),(-2719696793371279,0),(0,4305441243766194)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0878.rows batchQueries = true := by native_decide
theorem linksP878L1319S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P878L1319S0O0.localLedger k = some b → Target0878.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P878L1319S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP878L1330S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P878L1330S1O0.localLedger k = some b → Target0878.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P878L1330S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP878L1359S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P878L1359S1O0.localLedger k = some b → Target0878.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P878L1359S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP878L1359S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P878L1359S2O0.localLedger k = some b → Target0878.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P878L1359S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP878L1359S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P878L1359S3O0.localLedger k = some b → Target0878.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P878L1359S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP878L1359S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P878L1359S4O0.localLedger k = some b → Target0878.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P878L1359S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP878L1377S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P878L1377S12O0.localLedger k = some b → Target0878.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P878L1377S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP878L1377S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P878L1377S13O0.localLedger k = some b → Target0878.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P878L1377S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP878L1377S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P878L1377S14O0.localLedger k = some b → Target0878.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P878L1377S14O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP878L1377S15O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P878L1377S15O0.localLedger k = some b → Target0878.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P878L1377S15O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0878Block0003
