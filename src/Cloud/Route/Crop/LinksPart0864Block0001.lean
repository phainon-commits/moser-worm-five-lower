import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0864Block0001
import Cloud.Route.Crop.Target0864
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0864Block0001
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((864,1046,3,0),[(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-8140734788896584,-4305441243766195),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195)]),((864,1046,4,0),[(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-8003890212059155,-4305441243766195),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195)]),((864,1384,3,0),[(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-8382337416522293,-4305441243766195),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195)]),((864,1449,0,0),[(67205258644270184,68384298269608258),(339563412097365133,343100530973379353),(3537118876014220,5305678314021330),(9518938776799473,10878787173485113),(-10057463908001705,-8610882487532389),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(-679924198342820,0),(-5381801554707744,-4305441243766195)]),((864,1855,0,0),[(73100456770960552,75458536021636699),(343100530973379353,346637649849393573),(7074237752028440,8842797190035550),(4079545190056917,5439393586742556),(-10550881165480179,-8610882487532389),(0,2719696793371278),(-12916323731298583,-10763603109415486),(-4079545190056918,-2719696793371279),(-4843621399236970,-4305441243766195)]),((864,1855,1,0),[(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(4079545190056917,5439393586742556),(-9109780445613387,-8610882487532389),(0,2719696793371278),(-10763603109415486,-8849577591238666),(-4079545190056918,-2719696793371279),(-5381801554707744,-4305441243766195)]),((864,1950,0,0),[(73100456770960552,75458536021636699),(343100530973379353,346637649849393573),(7074237752028440,8842797190035550),(4079545190056917,5439393586742556),(-10552825279367322,-8610882487532389),(0,2719696793371278),(-12916323731298583,-10763603109415486),(-2719696793371279,-1359848396685640),(-5919981710178518,-5381801554707744)]),((864,1950,1,0),[(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(4079545190056917,5439393586742556),(-9093399592760745,-8610882487532389),(0,2719696793371278),(-10763603109415486,-8946778241564249),(-2719696793371279,-1359848396685640),(-6458161865649292,-5381801554707744)]),((864,3016,1,0),[(67205258644270184,68384298269608258),(339563412097365133,343100530973379353),(0,1768559438007110),(13598483966856391,14958332363542030),(-10752176936728892,-8610882487532389),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(-679924198342820,0),(-5381801554707744,-4305441243766195)]),((864,3075,3,0),[(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(0,3537118876014220),(12238635570170752,13598483966856391),(-8562413667478717,-6458161865649292),(5439393586742556,8159090380113834),(-8610882487532389,-5702759048919600),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195)]),((864,3075,4,0),[(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(0,3537118876014220),(12238635570170752,13598483966856391),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-8610882487532389,-4595751202081840),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195)]),((864,3075,5,0),[(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(0,3537118876014220),(12238635570170752,13598483966856391),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-8610882487532389,-4754012737019222),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195)]),((864,3075,6,0),[(70742377520284405,75458536021636699),(353711887601422013,360786125353450453),(0,3537118876014220),(12238635570170752,13598483966856391),(-8194918496733404,-6458161865649292),(5439393586742556,8159090380113834),(-8610882487532389,-5374994273798979),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195)]),((864,3075,7,0),[(70742377520284405,75458536021636699),(353711887601422013,360786125353450453),(0,3537118876014220),(12238635570170752,13598483966856391),(-8194918496733404,-6458161865649292),(8159090380113834,10878787173485113),(-8610882487532389,-5518233241531334),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195)]),((864,3092,0,0),[(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(0,3537118876014220),(16318180760227669,19037877553598947),(-12036845663970925,-8610882487532389),(5439393586742556,10878787173485113),(-15920899862410839,-12916323731298583),(-1699810495857050,-1359848396685640),(-6458161865649292,-4305441243766195)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0864.rows batchQueries = true := by native_decide
theorem linksP864L1046S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P864L1046S3O0.localLedger k = some b → Target0864.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P864L1046S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP864L1046S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P864L1046S4O0.localLedger k = some b → Target0864.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P864L1046S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP864L1384S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P864L1384S3O0.localLedger k = some b → Target0864.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P864L1384S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP864L1449S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P864L1449S0O0.localLedger k = some b → Target0864.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P864L1449S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP864L1855S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P864L1855S0O0.localLedger k = some b → Target0864.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P864L1855S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP864L1855S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P864L1855S1O0.localLedger k = some b → Target0864.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P864L1855S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP864L1950S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P864L1950S0O0.localLedger k = some b → Target0864.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P864L1950S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP864L1950S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P864L1950S1O0.localLedger k = some b → Target0864.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P864L1950S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP864L3016S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P864L3016S1O0.localLedger k = some b → Target0864.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P864L3016S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP864L3075S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P864L3075S3O0.localLedger k = some b → Target0864.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P864L3075S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP864L3075S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P864L3075S4O0.localLedger k = some b → Target0864.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P864L3075S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP864L3075S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P864L3075S5O0.localLedger k = some b → Target0864.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P864L3075S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP864L3075S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P864L3075S6O0.localLedger k = some b → Target0864.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P864L3075S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP864L3075S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P864L3075S7O0.localLedger k = some b → Target0864.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P864L3075S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP864L3075S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P864L3075S8O0.localLedger k = some b → Target0864.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P864L3075S8O0.localLedger at h
  simp at h
theorem linksP864L3092S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P864L3092S0O0.localLedger k = some b → Target0864.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P864L3092S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0864Block0001
