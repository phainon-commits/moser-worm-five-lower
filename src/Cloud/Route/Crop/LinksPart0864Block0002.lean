import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0864Block0002
import Cloud.Route.Crop.Target0864
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0864Block0002
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((864,3092,1,0),[(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(0,3537118876014220),(16318180760227669,21757574346970226),(-12159957504536605,-8610882487532389),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195)]),((864,3151,0,0),[(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(0,3537118876014220),(16318180760227669,19037877553598947),(-12159835006626741,-8610882487532389),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(-1699810495857050,-1359848396685640),(-6458161865649292,-4305441243766195)]),((864,3151,1,0),[(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(0,3537118876014220),(16318180760227669,19037877553598947),(-12159835006626741,-8610882487532389),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(-1699810495857050,-1359848396685640),(-6458161865649292,-4305441243766195)]),((864,3194,2,0),[(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(0,3537118876014220),(19037877553598947,21757574346970226),(-8173637727486183,-6458161865649292),(10878787173485113,13598483966856391),(-8610882487532389,-5935581458711788),(-1359848396685640,0),(-6458161865649292,-4305441243766195)]),((864,3194,3,0),[(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(0,3537118876014220),(19037877553598947,21757574346970226),(-8610882487532389,-6458161865649292),(10878787173485113,13598483966856391),(-8610882487532389,-4475602369782999),(-1359848396685640,0),(-6458161865649292,-4305441243766195)]),((864,3194,4,0),[(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(0,3537118876014220),(19037877553598947,21757574346970226),(-8610882487532389,-6458161865649292),(13598483966856391,16318180760227669),(-8610882487532389,-4584938239520509),(-1359848396685640,0),(-6458161865649292,-4305441243766195)]),((864,3194,5,0),[(70742377520284405,75458536021636699),(353711887601422013,360786125353450453),(0,3537118876014220),(19037877553598947,21757574346970226),(-8093939866752413,-6458161865649292),(10878787173485113,13598483966856391),(-8610882487532389,-6026928870673669),(-1359848396685640,0),(-6458161865649292,-4305441243766195)]),((864,3194,6,0),[(70742377520284405,75458536021636699),(353711887601422013,360786125353450453),(0,3537118876014220),(19037877553598947,21757574346970226),(-8133648645098894,-6458161865649292),(13598483966856391,16318180760227669),(-8610882487532389,-6461819509122656),(-1359848396685640,0),(-6458161865649292,-4305441243766195)]),((864,3220,0,0),[(66026219018932111,68384298269608258),(346637649849393573,350174768725407793),(3537118876014220,5305678314021330),(12238635570170752,13598483966856391),(-12280758458061490,-10763603109415486),(5439393586742556,8159090380113834),(-12916323731298583,-10763603109415486),(-679924198342820,0),(-4843621399236970,-4305441243766195)]),((864,3220,1,0),[(66026219018932111,68384298269608258),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-11272222357508141,-10763603109415486),(5439393586742556,8159090380113834),(-10763603109415486,-8804903324087032),(-1359848396685640,0),(-5381801554707744,-4305441243766195)]),((864,3239,0,0),[(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-12058930595967609,-8610882487532389),(8159090380113834,10878787173485113),(-12916323731298583,-8610882487532389),(-679924198342820,0),(-5381801554707744,-4305441243766195)]),((864,3239,1,0),[(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-12058930595967609,-8610882487532389),(5439393586742556,8159090380113834),(-12916323731298583,-8610882487532389),(-679924198342820,0),(-5381801554707744,-4305441243766195)]),((864,3239,2,0),[(66026219018932111,70742377520284405),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-12195499192219873,-8610882487532389),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(-1359848396685640,0),(-6458161865649292,-4305441243766195)]),((864,3755,1,0),[(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(-12712669514997008,-8610882487532389),(8159090380113834,10878787173485113),(-12916323731298583,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]),((864,3755,2,0),[(66026219018932111,70742377520284405),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(-12712669514997008,-8610882487532389),(5439393586742556,8159090380113834),(-12916323731298583,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]),((864,3755,3,0),[(66026219018932111,70742377520284405),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(-12712669514997008,-8610882487532389),(8159090380113834,10878787173485113),(-12916323731298583,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-2152720621883098)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0864.rows batchQueries = true := by native_decide
theorem linksP864L3092S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P864L3092S1O0.localLedger k = some b → Target0864.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P864L3092S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP864L3151S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P864L3151S0O0.localLedger k = some b → Target0864.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P864L3151S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP864L3151S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P864L3151S1O0.localLedger k = some b → Target0864.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P864L3151S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP864L3194S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P864L3194S2O0.localLedger k = some b → Target0864.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P864L3194S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP864L3194S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P864L3194S3O0.localLedger k = some b → Target0864.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P864L3194S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP864L3194S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P864L3194S4O0.localLedger k = some b → Target0864.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P864L3194S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP864L3194S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P864L3194S5O0.localLedger k = some b → Target0864.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P864L3194S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP864L3194S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P864L3194S6O0.localLedger k = some b → Target0864.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P864L3194S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP864L3220S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P864L3220S0O0.localLedger k = some b → Target0864.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P864L3220S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP864L3220S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P864L3220S1O0.localLedger k = some b → Target0864.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P864L3220S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP864L3239S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P864L3239S0O0.localLedger k = some b → Target0864.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P864L3239S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP864L3239S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P864L3239S1O0.localLedger k = some b → Target0864.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P864L3239S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP864L3239S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P864L3239S2O0.localLedger k = some b → Target0864.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P864L3239S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP864L3755S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P864L3755S1O0.localLedger k = some b → Target0864.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P864L3755S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP864L3755S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P864L3755S2O0.localLedger k = some b → Target0864.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P864L3755S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP864L3755S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P864L3755S3O0.localLedger k = some b → Target0864.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P864L3755S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0864Block0002
