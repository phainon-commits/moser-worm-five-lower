import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0898Block0018
import Cloud.Route.Crop.Target0898
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0898Block0018
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((898,3457,0,0),[(56593902016227524,75458536021636699),(339563412097365133,353711887601422013),(215764251436867428,219301370312881648),(-21757574346970227,-16318180760227671),(-1076360310941549,0),(-21757574346970227,-16318180760227671),(-7483230140002762,0),(-10878787173485114,-8159090380113836),(4305441243766194,5381801554707742)]),((898,3457,1,0),[(56593902016227524,75458536021636699),(339563412097365133,353711887601422013),(212227132560853208,219301370312881648),(-16318180760227671,-10878787173485114),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(-8458839522960480,0),(-10878787173485114,-8159090380113836),(4305441243766194,6458161865649291)]),((898,3457,2,0),[(56593902016227524,75458536021636699),(353711887601422013,367860363105478894),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(-8610882487532389,-762923467819429),(-10878787173485114,-8159090380113836),(4305441243766194,6458161865649291)]),((898,3457,3,0),[(56593902016227524,75458536021636699),(353711887601422013,367860363105478894),(212227132560853208,219301370312881648),(-16318180760227671,-10878787173485114),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(-8610882487532389,-836005000268636),(-10878787173485114,-8159090380113836),(4305441243766194,6458161865649291)]),((898,3457,4,0),[(56593902016227524,75458536021636699),(339563412097365133,353711887601422013),(212227132560853208,219301370312881648),(-21757574346970227,-10878787173485114),(-2152720621883098,0),(-10878787173485114,-5439393586742557),(-6961864624100739,0),(-10878787173485114,-8159090380113836),(4305441243766194,6458161865649291)]),((898,3475,0,0),[(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(215764251436867428,219301370312881648),(-21757574346970227,-16318180760227671),(-1076360310941549,0),(-16318180760227671,-10878787173485114),(-5754952526009093,-85337088043177),(-8159090380113836,-5439393586742557),(4305441243766194,5381801554707742)]),((898,3475,1,0),[(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(215764251436867428,219301370312881648),(-21757574346970227,-16318180760227671),(-1076360310941549,0),(-21757574346970227,-16318180760227671),(-6852568386039950,0),(-8159090380113836,-5439393586742557),(4305441243766194,5381801554707742)]),((898,3475,2,0),[(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(212227132560853208,219301370312881648),(-16318180760227671,-10878787173485114),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(-7097562044041084,0),(-8159090380113836,-5439393586742557),(4305441243766194,6458161865649291)]),((898,3475,3,0),[(61310060517579817,66026219018932111),(353711887601422013,367860363105478894),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(-2144658097686194,0),(-21757574346970227,-10878787173485114),(-8610882487532389,-1449851394086757),(-8159090380113836,-5439393586742557),(4305441243766194,6458161865649291)]),((898,3475,4,0),[(61310060517579817,66026219018932111),(353711887601422013,367860363105478894),(212227132560853208,219301370312881648),(-16318180760227671,-10878787173485114),(-2152720621883098,0),(-21328028940846973,-10878787173485114),(-8411717459339377,-1531841406886873),(-8159090380113836,-5439393586742557),(4305441243766194,6458161865649291)]),((898,3486,0,0),[(56593902016227524,61310060517579817),(367860363105478894,374934600857507334),(217532810874874538,219301370312881648),(-19037877553598949,-16318180760227671),(-1076360310941549,0),(-21757574346970227,-16318180760227671),(-8174699135846361,-4305441243766195),(-5439393586742557,-2719696793371279),(4305441243766194,5381801554707742)]),((898,3486,1,0),[(56593902016227524,61310060517579817),(374934600857507334,382008838609535774),(215764251436867428,219301370312881648),(-21757574346970227,-16318180760227671),(-2152720621883098,0),(-21757574346970227,-16318180760227671),(-7624092648283746,-4305441243766195),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]),((898,3508,0,0),[(66026219018932111,75458536021636699),(339563412097365133,353711887601422013),(215764251436867428,219301370312881648),(-21757574346970227,-16318180760227671),(-1076360310941549,0),(-16318180760227671,-10878787173485114),(-6730079123086757,0),(-5439393586742557,-2719696793371279),(4305441243766194,5381801554707742)]),((898,3508,1,0),[(66026219018932111,75458536021636699),(353711887601422013,367860363105478894),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(-8610882487532389,-615977857449763),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]),((898,3508,2,0),[(66026219018932111,75458536021636699),(339563412097365133,353711887601422013),(212227132560853208,219301370312881648),(-21757574346970227,-10878787173485114),(-2152720621883098,0),(-10878787173485114,-5439393586742557),(-6962841004499953,0),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]),((898,3508,3,0),[(66026219018932111,75458536021636699),(367860363105478894,382008838609535774),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(-8610882487532389,-2523797775628035),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0898.rows batchQueries = true := by native_decide
theorem linksP898L3457S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L3457S0O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L3457S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP898L3457S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L3457S1O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L3457S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP898L3457S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L3457S2O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L3457S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP898L3457S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L3457S3O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L3457S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP898L3457S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L3457S4O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L3457S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP898L3475S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L3475S0O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L3475S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP898L3475S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L3475S1O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L3475S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP898L3475S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L3475S2O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L3475S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP898L3475S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L3475S3O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L3475S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP898L3475S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L3475S4O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L3475S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP898L3486S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L3486S0O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L3486S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP898L3486S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L3486S1O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L3486S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP898L3508S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L3508S0O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L3508S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP898L3508S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L3508S1O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L3508S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP898L3508S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L3508S2O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L3508S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP898L3508S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P898L3508S3O0.localLedger k = some b → Target0898.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P898L3508S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0898Block0018
