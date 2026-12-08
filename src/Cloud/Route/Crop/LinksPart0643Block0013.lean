import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0643Block0013
import Cloud.Route.Crop.Target0643
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0643Block0013
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((643,4414,1,0),[(61310060517579817,66026219018932111),(325414936593308252,339563412097365133),(212227132560853208,219301370312881648),(-27196967933712784,-21757574346970227),(-1391521492288996,0),(-21757574346970227,-10878787173485114),(-4225813278898642,0),(-8159090380113836,-5439393586742557),(4305441243766194,6204013290325639)]),((643,4432,1,0),[(56593902016227524,61310060517579817),(325414936593308252,339563412097365133),(215764251436867428,219301370312881648),(-21757574346970227,-16318180760227671),(-1732072166895707,0),(-16318180760227671,-10878787173485114),(-3784381972638832,0),(-8159090380113836,-6799241983428197),(4305441243766194,6458161865649291)]),((643,4432,2,0),[(56593902016227524,61310060517579817),(325414936593308252,339563412097365133),(215764251436867428,219301370312881648),(-16318180760227671,-10878787173485114),(-949180098616487,0),(-21757574346970227,-16318180760227671),(-5430544193618759,0),(-8159090380113836,-6799241983428197),(4305441243766194,6035459048655880)]),((643,4432,3,0),[(56593902016227524,61310060517579817),(325414936593308252,339563412097365133),(215764251436867428,219301370312881648),(-16318180760227671,-10878787173485114),(-2152720621883098,0),(-16318180760227671,-10878787173485114),(-5401543173746314,0),(-8159090380113836,-6799241983428197),(4305441243766194,6458161865649291)]),((643,4432,4,0),[(56593902016227524,61310060517579817),(325414936593308252,339563412097365133),(215764251436867428,219301370312881648),(-16318180760227671,-10878787173485114),(-2152720621883098,0),(-10878787173485114,-5439393586742557),(-3508591619521828,0),(-8159090380113836,-6799241983428197),(4305441243766194,6458161865649291)]),((643,4439,1,0),[(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(217532810874874538,219301370312881648),(-19037877553598949,-16318180760227671),(-1076360310941549,0),(-16318180760227671,-13598483966856393),(-2884251478283963,0),(-6119317785085377,-5439393586742557),(4305441243766194,5381801554707742)]),((643,4439,2,0),[(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(217532810874874538,219301370312881648),(-16318180760227671,-13598483966856393),(-1076360310941549,0),(-16318180760227671,-13598483966856393),(-3527408739628893,0),(-6119317785085377,-5439393586742557),(4305441243766194,5381801554707742)]),((643,4439,3,0),[(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(217532810874874538,219301370312881648),(-16318180760227671,-13598483966856393),(-1076360310941549,0),(-13598483966856393,-10878787173485114),(-2692604939452869,-342992706468656),(-6119317785085377,-5439393586742557),(4305441243766194,5381801554707742)]),((643,4445,0,0),[(61310060517579817,66026219018932111),(311266461089251372,325414936593308252),(215764251436867428,219301370312881648),(-21757574346970227,-16318180760227671),(-1076360310941549,0),(-21757574346970227,-16318180760227671),(-5342094938089083,-768675104975536),(-8159090380113836,-5439393586742557),(4305441243766194,5381801554707742)]),((643,4445,1,0),[(61310060517579817,66026219018932111),(311266461089251372,325414936593308252),(212227132560853208,219301370312881648),(-16318180760227671,-10878787173485114),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(-6389676887123764,-712750485666760),(-8159090380113836,-5439393586742557),(4305441243766194,6458161865649291)]),((643,4445,2,0),[(61310060517579817,66026219018932111),(325414936593308252,339563412097365133),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(-2144658097686194,0),(-21757574346970227,-10878787173485114),(-6004658030084367,0),(-8159090380113836,-5439393586742557),(4305441243766194,6458161865649291)]),((643,4445,3,0),[(61310060517579817,66026219018932111),(325414936593308252,339563412097365133),(212227132560853208,219301370312881648),(-16318180760227671,-10878787173485114),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(-6414802649588849,0),(-8159090380113836,-5439393586742557),(4305441243766194,6458161865649291)]),((643,4445,4,0),[(61310060517579817,66026219018932111),(325414936593308252,339563412097365133),(212227132560853208,219301370312881648),(-21757574346970227,-10878787173485114),(-2152720621883098,0),(-10878787173485114,-5439393586742557),(-4549479418070386,0),(-8159090380113836,-5439393586742557),(4305441243766194,6458161865649291)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0643.rows batchQueries = true := by native_decide
theorem linksP643L4414S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L4414S1O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L4414S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP643L4414S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L4414S2O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L4414S2O0.localLedger at h
  simp at h
theorem linksP643L4432S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L4432S1O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L4432S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP643L4432S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L4432S2O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L4432S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP643L4432S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L4432S3O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L4432S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP643L4432S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L4432S4O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L4432S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP643L4439S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L4439S1O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L4439S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP643L4439S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L4439S2O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L4439S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP643L4439S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L4439S3O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L4439S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP643L4445S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L4445S0O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L4445S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP643L4445S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L4445S1O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L4445S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP643L4445S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L4445S2O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L4445S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP643L4445S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L4445S3O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L4445S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP643L4445S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L4445S4O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L4445S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP643L4475S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L4475S0O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L4475S0O0.localLedger at h
  simp at h
theorem linksP643L4475S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P643L4475S1O0.localLedger k = some b → Target0643.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P643L4475S1O0.localLedger at h
  simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0643Block0013
