import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0880Block0011
import Cloud.Route.Crop.Target0880
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0880Block0011
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((880,11587,1,0),[(67794778456939221,68384298269608258),(343100530973379353,344869090411386463),(0,3537118876014220),(15978218661056259,16318180760227669),(-10527014969758876,-9687242798473938),(12238635570170752,12578597669342161),(-10763603109415486,-9874228652122657),(2719696793371278,4079545190056917),(-4305441243766195,-3229080932824647)]),((880,11595,0,0),[(67205258644270184,68384298269608258),(341331971535372243,343100530973379353),(3537118876014220,5305678314021330),(15978218661056259,16318180760227669),(-8879972565267777,-8610882487532389),(12238635570170752,12578597669342161),(-9687242798473938,-9418152720738551),(2719696793371278,4079545190056917),(-3229080932824647,-2255670747636965)]),((880,11679,0,0),[(68384298269608258,70742377520284405),(342658391113877575,343100530973379353),(0,3537118876014220),(15260338530377928,16318180760227669),(-9418152720738551,-9149062643003164),(12238635570170752,13412286062998476),(-10763603109415486,-10191065172531486),(1359848396685639,2719696793371278),(-3229080932824647,-2203209216297652)]),((880,11682,4,0),[(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(13598483966856391,14958332363542030),(-9687242798473938,-8610882487532389),(10878787173485113,12238635570170752),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-2152720621883098,-583950418627725)]),((880,11682,5,0),[(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(13598483966856391,14958332363542030),(-9687242798473938,-8610882487532389),(10878787173485113,12238635570170752),(-10763603109415486,-9687242798473938),(4079545190056917,5439393586742556),(-2152720621883098,-548232189839065)]),((880,11682,6,0),[(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(14958332363542030,16318180760227669),(-9687242798473938,-8610882487532389),(10878787173485113,12238635570170752),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-2152720621883098,-85282324271708)]),((880,11682,7,0),[(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(14958332363542030,16318180760227669),(-9687242798473938,-8610882487532389),(10878787173485113,12238635570170752),(-10763603109415486,-9687242798473938),(4079545190056917,5439393586742556),(-2152720621883098,-38229435940882)]),((880,11716,4,0),[(68384298269608258,70742377520284405),(346637649849393573,350174768725407793),(0,3537118876014220),(13598483966856391,14958332363542030),(-9989190778802649,-8610882487532389),(10878787173485113,13598483966856391),(-10763603109415486,-9192184789579220),(0,2719696793371278),(-2152720621883098,-707279152551460)]),((880,11716,5,0),[(68384298269608258,70742377520284405),(346637649849393573,350174768725407793),(0,3537118876014220),(14958332363542030,16318180760227669),(-10683889396011028,-8610882487532389),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2152720621883098,-32338727628281)]),((880,11716,16,0),[(68384298269608258,70742377520284405),(346637649849393573,350174768725407793),(0,3537118876014220),(13598483966856391,14958332363542030),(-10084035145803191,-8610882487532389),(10878787173485113,13598483966856391),(-10763603109415486,-9022940236158577),(2719696793371278,5439393586742556),(-2152720621883098,-612375698323807)]),((880,11716,17,0),[(68384298269608258,70742377520284405),(346637649849393573,350174768725407793),(0,3537118876014220),(14958332363542030,16318180760227669),(-10713675123082546,-8610882487532389),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,-4177899302319)]),((880,11730,1,0),[(69563337894946331,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(14958332363542030,15638256561884849),(-9334987808867646,-8610882487532389),(13598483966856391,14278408165199210),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-2152720621883098,-648401613039009)]),((880,11730,2,0),[(69563337894946331,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(14958332363542030,15638256561884849),(-9627585595793996,-8610882487532389),(13598483966856391,14278408165199210),(-10763603109415486,-9687242798473938),(4079545190056917,5439393586742556),(-2152720621883098,-161923501866389)]),((880,11730,3,0),[(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(14958332363542030,15638256561884849),(-9791564900818288,-8610882487532389),(13598483966856391,14278408165199210),(-10763603109415486,-9687242798473938),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0880.rows batchQueries = true := by native_decide
theorem linksP880L11587S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L11587S1O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L11587S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP880L11595S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L11595S0O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L11595S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP880L11679S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L11679S0O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L11679S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP880L11682S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L11682S4O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L11682S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP880L11682S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L11682S5O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L11682S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP880L11682S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L11682S6O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L11682S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP880L11682S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L11682S7O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L11682S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP880L11683S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L11683S5O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L11683S5O0.localLedger at h
  simp at h
theorem linksP880L11683S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L11683S6O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L11683S6O0.localLedger at h
  simp at h
theorem linksP880L11716S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L11716S4O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L11716S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP880L11716S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L11716S5O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L11716S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP880L11716S16O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L11716S16O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L11716S16O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP880L11716S17O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L11716S17O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L11716S17O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP880L11730S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L11730S1O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L11730S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP880L11730S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L11730S2O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L11730S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP880L11730S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L11730S3O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L11730S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0880Block0011
