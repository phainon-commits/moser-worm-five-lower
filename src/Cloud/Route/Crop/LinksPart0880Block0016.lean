import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0880Block0016
import Cloud.Route.Crop.Target0880
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0880Block0016
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((880,11833,0,0),[(70152857707615368,70742377520284405),(346637649849393573,350174768725407793),(0,3537118876014220),(17678029156913308,19037877553598947),(-10763603109415486,-9687242798473938),(14278408165199210,14618370264370620),(-11301783264886261,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2385474576960948)]),((880,11833,1,0),[(70152857707615368,70742377520284405),(346637649849393573,350174768725407793),(0,3537118876014220),(16318180760227669,17678029156913308),(-10763603109415486,-9687242798473938),(14278408165199210,14618370264370620),(-11301783264886261,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2463758667699693)]),((880,11842,0,0),[(70447617613949886,70742377520284405),(341331971535372243,342216251254375798),(0,3537118876014220),(16318180760227669,17678029156913308),(-9532389587734550,-8610882487532389),(14278408165199210,14448389214784915),(-10763603109415486,-10225422953944712),(2719696793371278,4079545190056917),(-4305441243766195,-3229080932824647)]),((880,11842,1,0),[(70152857707615368,70447617613949886),(341331971535372243,342216251254375798),(0,3537118876014220),(16318180760227669,17678029156913308),(-9506172152719790,-8610882487532389),(14278408165199210,14448389214784915),(-10763603109415486,-10225422953944712),(2719696793371278,4079545190056917),(-4305441243766195,-3229080932824647)]),((880,11842,2,0),[(69563337894946331,70742377520284405),(341331971535372243,342216251254375798),(0,3537118876014220),(16318180760227669,17678029156913308),(-9592044628686669,-8610882487532389),(14278408165199210,14618370264370620),(-10763603109415486,-10225422953944712),(4079545190056917,5439393586742556),(-4305441243766195,-2375980268370511)]),((880,11842,3,0),[(69563337894946331,70742377520284405),(341331971535372243,342216251254375798),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-9592020129104696,-8610882487532389),(14278408165199210,14618370264370620),(-10763603109415486,-10225422953944712),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]),((880,11842,4,0),[(69563337894946331,70742377520284405),(341331971535372243,342216251254375798),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-9592042466958848,-8610882487532389),(14278408165199210,14618370264370620),(-10763603109415486,-10225422953944712),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]),((880,11846,0,0),[(68384298269608258,70742377520284405),(339563412097365133,341331971535372243),(0,3537118876014220),(16318180760227669,17678029156913308),(-8879972565267777,-8610882487532389),(13598483966856391,14278408165199210),(-10225422953944712,-9687242798473938),(2719696793371278,4079545190056917),(-4305441243766195,-2416754057956872)]),((880,11846,2,0),[(68384298269608258,70742377520284405),(339563412097365133,341331971535372243),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-9479928056395236,-8610882487532389),(13598483966856391,14958332363542030),(-10225422953944712,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]),((880,11846,4,0),[(68384298269608258,70742377520284405),(339563412097365133,341331971535372243),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-9479925894667415,-8610882487532389),(13598483966856391,14958332363542030),(-10225422953944712,-9687242798473938),(2719696793371278,5439393586742556),(-3920611177623177,-2152720621883098)]),((880,11847,0,0),[(68384298269608258,70742377520284405),(342658391113877575,343100530973379353),(0,3537118876014220),(16356846865188421,17678029156913308),(-9418152720738551,-9149062643003164),(13598483966856391,14278408165199210),(-10225422953944712,-9687242798473938),(2719696793371278,4079545190056917),(-4305441243766195,-3229080932824647)]),((880,11854,0,0),[(68384298269608258,69563337894946331),(342216251254375798,343100530973379353),(5305678314021330,7074237752028440),(16318180760227669,17678029156913308),(-9118353137576079,-8610882487532389),(14278408165199210,14618370264370620),(-10225422953944712,-9956332876209325),(4079545190056917,5439393586742556),(-3229080932824647,-2152720621883098)]),((880,11881,1,0),[(69563337894946331,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(16318180760227669,17678029156913308),(-9687242798473938,-9149062643003164),(14618370264370620,14958332363542030),(-10763603109415486,-10225422953944712),(4079545190056917,5439393586742556),(-4305441243766195,-2264134632632660)]),((880,11881,7,0),[(69563337894946331,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(17504348197571736,17678029156913308),(-9212510075129499,-9149062643003164),(14618370264370620,14919294261252058),(-10669250175206283,-10225422953944712),(2719696793371278,4079545190056917),(-2152720621883098,-1906216636710928)]),((880,11881,8,0),[(69563337894946331,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(16452221576081083,17678029156913308),(-9596862399424045,-9149062643003164),(14618370264370620,14958332363542030),(-10763603109415486,-10225422953944712),(4079545190056917,5439393586742556),(-2152720621883098,-1062514444247160)]),((880,11881,9,0),[(69563337894946331,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(17678029156913308,19037877553598947),(-9687242798473938,-9149062643003164),(14618370264370620,14958332363542030),(-10763603109415486,-10225422953944712),(2719696793371278,4079545190056917),(-2152720621883098,-418711546859651)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0880.rows batchQueries = true := by native_decide
theorem linksP880L11833S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L11833S0O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L11833S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP880L11833S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L11833S1O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L11833S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP880L11842S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L11842S0O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L11842S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP880L11842S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L11842S1O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L11842S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP880L11842S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L11842S2O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L11842S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP880L11842S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L11842S3O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L11842S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP880L11842S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L11842S4O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L11842S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP880L11846S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L11846S0O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L11846S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP880L11846S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L11846S2O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L11846S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP880L11846S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L11846S4O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L11846S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP880L11847S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L11847S0O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L11847S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP880L11854S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L11854S0O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L11854S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP880L11881S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L11881S1O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L11881S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP880L11881S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L11881S7O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L11881S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP880L11881S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L11881S8O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L11881S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP880L11881S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L11881S9O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L11881S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0880Block0016
