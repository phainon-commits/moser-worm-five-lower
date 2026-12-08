import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0880Block0022
import Cloud.Route.Crop.Target0880
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0880Block0022
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((880,12510,3,0),[(70742377520284405,75458536021636699),(351059048444411348,351943328163414903),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-9149062643003164,-8610882487532389),(13598483966856391,14958332363542030),(-9687242798473938,-9149062643003164),(4079545190056917,5439393586742556),(-3229080932824647,-2243890772163645)]),((880,12512,0,0),[(73100456770960552,75458536021636699),(351059048444411348,351943328163414903),(7074237752028440,10611356628042660),(13803748310096743,14958332363542030),(-8879972565267777,-8610882487532389),(13598483966856391,14937526994271475),(-9687242798473938,-9552697759606245),(4079545190056917,5439393586742556),(-3229080932824647,-2152720621883098)]),((880,12651,7,0),[(70742377520284405,75458536021636699),(350174768725407793,351943328163414903),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-8610882487532389,-7534522176590841),(12238635570170752,13598483966856391),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,-50058410578148)]),((880,12654,1,0),[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-8610882487532389,-7534522176590841),(13598483966856391,14958332363542030),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-227310724424226)]),((880,12654,2,0),[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-8610882487532389,-7534522176590841),(13598483966856391,14958332363542030),(-10763603109415486,-8610882487532389),(4079545190056917,5439393586742556),(-2152720621883098,-202804657267867)]),((880,12661,5,0),[(73100456770960552,74279496396298625),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(-8610882487532389,-7534522176590841),(13598483966856391,14958332363542030),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-4277588821942714,-2152720621883098)]),((880,12664,0,0),[(73100456770960552,74279496396298625),(346637649849393573,348406209287400683),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-8476337448664696),(13598483966856391,14278408165199210),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-4227728569748170,-3229080932824647)]),((880,12674,0,0),[(74279496396298625,75458536021636699),(346637649849393573,348406209287400683),(8842797190035550,10611356628042660),(14958332363542030,16318180760227669),(-8341792409797002,-8072702332061615),(14278408165199210,14958332363542030),(-10763603109415486,-9687242798473938),(4759469388399736,5439393586742556),(-3227042423489313,-2152720621883098)]),((880,12680,16,0),[(70742377520284405,71921417145622478),(343100530973379353,343984810692382908),(0,3537118876014220),(16318180760227669,17678029156913308),(-8610882487532389,-8072702332061615),(10878787173485113,12238635570170752),(-10493217075851327,-9687242798473938),(2719696793371278,4079545190056917),(-2152720621883098,-1031855379135903)]),((880,12680,17,0),[(70742377520284405,71921417145622478),(343100530973379353,343984810692382908),(0,3537118876014220),(16318180760227669,17678029156913308),(-8610882487532389,-8072702332061615),(10878787173485113,12238635570170752),(-10593624289111597,-9687242798473938),(4079545190056917,5439393586742556),(-2152720621883098,-1020540895720067)]),((880,12680,18,0),[(70742377520284405,71921417145622478),(343100530973379353,343984810692382908),(0,3537118876014220),(16318180760227669,17678029156913308),(-8610882487532389,-8072702332061615),(12238635570170752,13598483966856391),(-10493270398470915,-9687242798473938),(2719696793371278,4079545190056917),(-2152720621883098,-1031666588239523)]),((880,12680,19,0),[(70742377520284405,71921417145622478),(343100530973379353,343984810692382908),(0,3537118876014220),(16318180760227669,17678029156913308),(-8610882487532389,-8072702332061615),(12238635570170752,13598483966856391),(-10593674729427423,-9687242798473938),(4079545190056917,5439393586742556),(-2152720621883098,-1020352104823688)]),((880,12680,20,0),[(70742377520284405,71921417145622478),(343100530973379353,343984810692382908),(0,3537118876014220),(17678029156913308,19037877553598947),(-8610882487532389,-8072702332061615),(10878787173485113,12238635570170752),(-10369927973604313,-9687242798473938),(2719696793371278,4079545190056917),(-2152720621883098,-1076247901094849)]),((880,12680,21,0),[(70742377520284405,71921417145622478),(343100530973379353,343984810692382908),(0,3537118876014220),(17678029156913308,19037877553598947),(-8610882487532389,-8072702332061615),(10878787173485113,12238635570170752),(-10470317893042014,-9687242798473938),(4079545190056917,5439393586742556),(-2152720621883098,-1065040783494130)]),((880,12680,22,0),[(70742377520284405,71921417145622478),(343100530973379353,343984810692382908),(0,3537118876014220),(17678029156913308,19037877553598947),(-8610882487532389,-8072702332061615),(12238635570170752,13598483966856391),(-10369949590882524,-9687242798473938),(2719696793371278,4079545190056917),(-2152720621883098,-1076057669046589)]),((880,12680,23,0),[(70742377520284405,71921417145622478),(343100530973379353,343984810692382908),(0,3537118876014220),(17678029156913308,19037877553598947),(-8610882487532389,-8072702332061615),(12238635570170752,13598483966856391),(-10470339510320225,-9687242798473938),(4079545190056917,5439393586742556),(-2152720621883098,-1064850551445870)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0880.rows batchQueries = true := by native_decide
theorem linksP880L12510S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L12510S3O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L12510S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP880L12512S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L12512S0O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L12512S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP880L12651S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L12651S7O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L12651S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP880L12654S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L12654S1O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L12654S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP880L12654S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L12654S2O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L12654S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP880L12661S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L12661S5O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L12661S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP880L12664S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L12664S0O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L12664S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP880L12674S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L12674S0O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L12674S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP880L12680S16O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L12680S16O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L12680S16O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP880L12680S17O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L12680S17O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L12680S17O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP880L12680S18O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L12680S18O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L12680S18O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP880L12680S19O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L12680S19O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L12680S19O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP880L12680S20O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L12680S20O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L12680S20O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP880L12680S21O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L12680S21O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L12680S21O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP880L12680S22O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L12680S22O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L12680S22O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP880L12680S23O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L12680S23O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L12680S23O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0880Block0022
