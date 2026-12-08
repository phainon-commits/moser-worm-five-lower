import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0882Block0000
import Cloud.Route.Crop.Target0882
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0882Block0000
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((882,120,0,0),[(66026219018932111,68384298269608258),(339563412097365133,346637649849393573),(0,3537118876014220),(2719696793371278,5439393586742556),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-8610882487532389,-5193205934408214),(1359848396685639,2719696793371278),(0,538180155470774)]),((882,120,1,0),[(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(0,3537118876014220),(5439393586742556,8159090380113834),(-8610882487532389,-7534522176590841),(0,5439393586742556),(-8610882487532389,-4910495890535748),(1359848396685639,2719696793371278),(0,1076360310941548)]),((882,120,2,0),[(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(0,3537118876014220),(8159090380113834,10878787173485113),(-8610882487532389,-7534522176590841),(0,5439393586742556),(-8610882487532389,-4910495890535748),(1359848396685639,2719696793371278),(0,1076360310941548)]),((882,133,2,0),[(66026219018932111,70742377520284405),(353711887601422013,367860363105478894),(3537118876014220,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,-6458161865649292),(5439393586742556,10878787173485113),(-8610882487532389,-4708807405399528),(0,2719696793371278),(0,2152720621883097)]),((882,147,0,0),[(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(0,3537118876014220),(2719696793371278,5439393586742556),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-8610882487532389,-5295354779716380),(0,679924198342819),(0,538180155470774)]),((882,147,1,0),[(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(0,3537118876014220),(5439393586742556,8159090380113834),(-8610882487532389,-7534522176590841),(0,5439393586742556),(-8610882487532389,-5213513926135923),(0,1359848396685639),(0,1076360310941548)]),((882,162,0,0),[(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(1768559438007110,3537118876014220),(10878787173485113,13598483966856391),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-8610882487532389,-4320469575578744),(0,2719696793371278),(0,538180155470774)]),((882,162,1,0),[(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(0,3537118876014220),(10878787173485113,13598483966856391),(-8610882487532389,-6458161865649292),(5439393586742556,10878787173485113),(-8610882487532389,-5732479924156484),(0,2719696793371278),(0,2152720621883097)]),((882,314,2,0),[(66026219018932111,70742377520284405),(353711887601422013,367860363105478894),(3537118876014220,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,-6458161865649292),(5439393586742556,10878787173485113),(-8610882487532389,-4557771805992269),(2719696793371278,5439393586742556),(0,2152720621883097)]),((882,958,1,0),[(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-16901969049268811,-8610882487532389),(0,2719696793371278),(0,2152720621883097)]),((882,958,3,0),[(66026219018932111,70742377520284405),(353711887601422013,367860363105478894),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-8610882487532389,-494751764120055),(0,2719696793371278),(0,2152720621883097)]),((882,958,4,0),[(66026219018932111,70742377520284405),(382008838609535774,396157314113592655),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-14917894902775842,-8610882487532389),(0,2719696793371278),(0,2152720621883097)]),((882,958,5,0),[(66026219018932111,70742377520284405),(382008838609535774,396157314113592655),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(-7627736600814244,-4305441243766195),(16318180760227669,21757574346970226),(-12115982196047139,-8610882487532389),(0,2719696793371278),(0,2152720621883097)]),((882,958,6,0),[(66026219018932111,70742377520284405),(382008838609535774,396157314113592655),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-8610882487532389,-5279288818549684),(0,2719696793371278),(0,2152720621883097)]),((882,971,0,0),[(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(7074237752028440,8842797190035550),(10878787173485113,12238635570170752),(-5381801554707744,-4305441243766195),(6799241983428195,8159090380113834),(-6458161865649292,-4753264779193108),(4079545190056917,5439393586742556),(0,269090077735387)]),((882,1121,0,0),[(74279496396298625,75458536021636699),(343100530973379353,346637649849393573),(10611356628042660,11495636347046215),(1359848396685639,2719696793371278),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-6458161865649292,-4951672482072781),(0,1359848396685639),(0,1076360310941548)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0882.rows batchQueries = true := by native_decide
theorem linksP882L120S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P882L120S0O0.localLedger k = some b → Target0882.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P882L120S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP882L120S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P882L120S1O0.localLedger k = some b → Target0882.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P882L120S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP882L120S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P882L120S2O0.localLedger k = some b → Target0882.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P882L120S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP882L133S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P882L133S2O0.localLedger k = some b → Target0882.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P882L133S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP882L147S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P882L147S0O0.localLedger k = some b → Target0882.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P882L147S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP882L147S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P882L147S1O0.localLedger k = some b → Target0882.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P882L147S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP882L162S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P882L162S0O0.localLedger k = some b → Target0882.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P882L162S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP882L162S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P882L162S1O0.localLedger k = some b → Target0882.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P882L162S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP882L314S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P882L314S2O0.localLedger k = some b → Target0882.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P882L314S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP882L958S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P882L958S1O0.localLedger k = some b → Target0882.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P882L958S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP882L958S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P882L958S3O0.localLedger k = some b → Target0882.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P882L958S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP882L958S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P882L958S4O0.localLedger k = some b → Target0882.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P882L958S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP882L958S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P882L958S5O0.localLedger k = some b → Target0882.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P882L958S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP882L958S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P882L958S6O0.localLedger k = some b → Target0882.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P882L958S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP882L971S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P882L971S0O0.localLedger k = some b → Target0882.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P882L971S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP882L1121S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P882L1121S0O0.localLedger k = some b → Target0882.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P882L1121S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0882Block0000
