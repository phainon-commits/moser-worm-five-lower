import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0880Block0029
import Cloud.Route.Crop.Target0880
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0880Block0029
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((880,13806,1,0),[(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(-12503483437201142,-8610882487532389),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(5439393586742556,6799241983428195),(-4843621399236970,-4305441243766195)]),((880,13944,1,0),[(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(10611356628042660,14148475504056880),(9518938776799473,10878787173485113),(-11524445553919100,-8610882487532389),(8159090380113834,10878787173485113),(-12916323731298583,-8805816293803492),(5439393586742556,6799241983428195),(-2152720621883098,-1076360310941549)]),((880,13944,2,0),[(66026219018932111,70742377520284405),(346637649849393573,353711887601422013),(10611356628042660,14148475504056880),(9518938776799473,10878787173485113),(-12379617153625884,-8610882487532389),(5439393586742556,8159090380113834),(-12916323731298583,-8610882487532389),(5439393586742556,6799241983428195),(-2152720621883098,-1076360310941549)]),((880,13944,3,0),[(66026219018932111,70742377520284405),(346637649849393573,353711887601422013),(10611356628042660,14148475504056880),(9518938776799473,10878787173485113),(-11459066257696607,-8610882487532389),(8159090380113834,10878787173485113),(-12916323731298583,-8610882487532389),(5439393586742556,6799241983428195),(-2152720621883098,-1076360310941549)]),((880,13944,4,0),[(66026219018932111,70742377520284405),(353711887601422013,360786125353450453),(10611356628042660,14148475504056880),(9518938776799473,10878787173485113),(-12379617153625884,-8610882487532389),(2719696793371278,5439393586742556),(-12916323731298583,-8610882487532389),(5439393586742556,6799241983428195),(-2152720621883098,-1076360310941549)]),((880,13944,5,0),[(66026219018932111,70742377520284405),(353711887601422013,360786125353450453),(10611356628042660,14148475504056880),(9518938776799473,10878787173485113),(-10179316181823603,-8610882487532389),(5439393586742556,8159090380113834),(-8610882487532389,-7016389884933297),(5439393586742556,6799241983428195),(-2152720621883098,-1076360310941549)]),((880,13958,0,0),[(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(0,3537118876014220),(16318180760227669,21757574346970226),(-12397682713027133,-8610882487532389),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(5439393586742556,8159090380113834),(-6996342021120067,-6458161865649292)]),((880,13958,1,0),[(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(0,7074237752028440),(16318180760227669,21757574346970226),(-12817277685989690,-8610882487532389),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292)]),((880,13958,2,0),[(66026219018932111,70742377520284405),(353711887601422013,367860363105478894),(0,7074237752028440),(16318180760227669,21757574346970226),(-12817277685989690,-8610882487532389),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292)]),((880,14029,0,0),[(67205258644270184,68384298269608258),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-12511292318667032,-10763603109415486),(8159090380113834,10878787173485113),(-12916323731298583,-10763603109415486),(5439393586742556,6119317785085375),(-4843621399236970,-4305441243766195)]),((880,14029,1,0),[(66026219018932111,68384298269608258),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-11922751110723150,-10763603109415486),(8159090380113834,10878787173485113),(-10763603109415486,-8691721019979778),(5439393586742556,6799241983428195),(-5381801554707744,-4305441243766195)]),((880,14066,0,0),[(69563337894946331,70742377520284405),(343100530973379353,346637649849393573),(1768559438007110,3537118876014220),(13598483966856391,14958332363542030),(-11829345733875546,-10763603109415486),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(5439393586742556,6119317785085375),(-6458161865649292,-4305441243766195)]),((880,14066,1,0),[(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(0,3537118876014220),(13598483966856391,14958332363542030),(-11996926477449853,-10763603109415486),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(5439393586742556,6799241983428195),(-6458161865649292,-4305441243766195)]),((880,14125,0,0),[(67205258644270184,68384298269608258),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-12481742940503959,-10763603109415486),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(5439393586742556,6119317785085375),(-4843621399236970,-4305441243766195)]),((880,14188,0,0),[(67794778456939221,68384298269608258),(343100530973379353,346637649849393573),(0,3537118876014220),(16318180760227669,19037877553598947),(-12188374857897343,-10763603109415486),(13598483966856391,16318180760227669),(-12916323731298583,-10763603109415486),(5439393586742556,6119317785085375),(-5381801554707744,-4305441243766195)]),((880,14188,1,0),[(67794778456939221,68384298269608258),(339563412097365133,343100530973379353),(0,3537118876014220),(16318180760227669,19037877553598947),(-12073899840553048,-10763603109415486),(13598483966856391,16318180760227669),(-12916323731298583,-10763603109415486),(5439393586742556,6119317785085375),(-5381801554707744,-4305441243766195)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0880.rows batchQueries = true := by native_decide
theorem linksP880L13806S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L13806S1O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L13806S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP880L13944S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L13944S1O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L13944S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP880L13944S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L13944S2O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L13944S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP880L13944S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L13944S3O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L13944S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP880L13944S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L13944S4O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L13944S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP880L13944S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L13944S5O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L13944S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP880L13958S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L13958S0O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L13958S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP880L13958S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L13958S1O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L13958S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP880L13958S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L13958S2O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L13958S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP880L14029S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L14029S0O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L14029S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP880L14029S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L14029S1O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L14029S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP880L14066S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L14066S0O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L14066S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP880L14066S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L14066S1O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L14066S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP880L14125S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L14125S0O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L14125S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP880L14188S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L14188S0O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L14188S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP880L14188S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L14188S1O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L14188S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0880Block0029
