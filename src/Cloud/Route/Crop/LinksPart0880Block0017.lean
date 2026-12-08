import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0880Block0017
import Cloud.Route.Crop.Target0880
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0880Block0017
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((880,11881,10,0),[(69563337894946331,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(17678029156913308,19037877553598947),(-9687242798473938,-9149062643003164),(14618370264370620,14958332363542030),(-10763603109415486,-10225422953944712),(4079545190056917,5439393586742556),(-2152720621883098,-347789580503761)]),((880,11891,1,0),[(69563337894946331,70742377520284405),(343100530973379353,343984810692382908),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-9143504120199077,-8610882487532389),(13598483966856391,14278408165199210),(-9687242798473938,-9149062643003164),(4079545190056917,5439393586742556),(-3229080932824647,-2152720621883098)]),((880,11902,0,0),[(69563337894946331,70742377520284405),(344869090411386463,345753370130390018),(7074237752028440,8842797190035550),(16333366898171163,17678029156913308),(-8879972565267777,-8610882487532389),(13598483966856391,14278408165199210),(-9687242798473938,-9552697759606245),(4079545190056917,5439393586742556),(-3229080932824647,-2152720621883098)]),((880,11927,4,0),[(68384298269608258,69563337894946331),(339563412097365133,341331971535372243),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-8072702332061615),(12238635570170752,13598483966856391),(-10225422953944712,-9687242798473938),(1359848396685639,2719696793371278),(-2152720621883098,-237532814714446)]),((880,11927,15,0),[(68384298269608258,69563337894946331),(339563412097365133,341331971535372243),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-8072702332061615),(12238635570170752,13598483966856391),(-10225422953944712,-9687242798473938),(2719696793371278,4079545190056917),(-2152720621883098,-112450198951828)]),((880,11970,0,0),[(66615738831601147,67205258644270184),(339563412097365133,341331971535372243),(0,3537118876014220),(16318180760227669,17678029156913308),(-8610882487532389,-8341792409797002),(12238635570170752,13598483966856391),(-9956332876209325,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,-2251637684098662)]),((880,11971,0,0),[(66615738831601147,67205258644270184),(341331971535372243,343100530973379353),(0,3537118876014220),(16318180760227669,17678029156913308),(-8610882487532389,-8341792409797002),(12238635570170752,13598483966856391),(-9956332876209325,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,-2348003907485285)]),((880,11982,0,0),[(67794778456939221,68384298269608258),(343984810692382908,344869090411386463),(0,3537118876014220),(16318180760227669,17678029156913308),(-8610882487532389,-8341792409797002),(12238635570170752,13598483966856391),(-9956332876209325,-9687242798473938),(2719696793371278,4079545190056917),(-4305441243766195,-2202184557310432)]),((880,12012,0,0),[(69563337894946331,70742377520284405),(341331971535372243,343100530973379353),(5305678314021330,7074237752028440),(13258521867684981,13598483966856391),(-8072702332061615,-7803612254326228),(10878787173485113,11048768223070817),(-9687242798473938,-8644162287338805),(4079545190056917,5439393586742556),(-3229080932824647,-2152720621883098)]),((880,12092,2,0),[(68384298269608258,69563337894946331),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-7534522176590841,-6996342021120067),(12238635570170752,12918559768513571),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-4130084044643314,-2152720621883098)]),((880,12093,5,0),[(69563337894946331,70742377520284405),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-7534522176590841,-6996342021120067),(12238635570170752,12918559768513571),(-9687242798473938,-8610882487532389),(4079545190056917,5439393586742556),(-4249326392409158,-2152720621883098)]),((880,12112,5,0),[(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-7534522176590841,-6996342021120067),(10878787173485113,13598483966856391),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-4126790292019841,-2152720621883098)]),((880,12152,0,0),[(70152857707615368,70742377520284405),(343100530973379353,344869090411386463),(0,3537118876014220),(16318180760227669,17678029156913308),(-8610882487532389,-8072702332061615),(14278408165199210,14618370264370620),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-4305441243766195,-2273437268022957)]),((880,12208,0,0),[(70742377520284405,71331897332953441),(342658391113877575,343100530973379353),(1768559438007110,3537118876014220),(12918559768513571,13598483966856391),(-9149062643003164,-8879972565267777),(10878787173485113,12238635570170752),(-11819104188034935,-10763603109415486),(2719696793371278,4079545190056917),(-4305441243766195,-3229080932824647)]),((880,12208,1,0),[(70742377520284405,71331897332953441),(342658391113877575,343100530973379353),(1768559438007110,3537118876014220),(12238635570170752,12918559768513571),(-9149062643003164,-8879972565267777),(10878787173485113,12238635570170752),(-11592129251998926,-10763603109415486),(2719696793371278,4079545190056917),(-4305441243766195,-3229080932824647)]),((880,12209,9,0),[(70742377520284405,71921417145622478),(342216251254375798,343100530973379353),(3537118876014220,5305678314021330),(12238635570170752,13598483966856391),(-9149062643003164,-8610882487532389),(10878787173485113,12238635570170752),(-9687242798473938,-8947273277235289),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0880.rows batchQueries = true := by native_decide
theorem linksP880L11881S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L11881S10O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L11881S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP880L11891S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L11891S1O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L11891S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP880L11902S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L11902S0O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L11902S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP880L11927S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L11927S4O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L11927S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP880L11927S15O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L11927S15O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L11927S15O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP880L11970S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L11970S0O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L11970S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP880L11971S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L11971S0O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L11971S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP880L11982S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L11982S0O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L11982S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP880L12012S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L12012S0O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L12012S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP880L12092S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L12092S2O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L12092S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP880L12093S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L12093S5O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L12093S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP880L12112S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L12112S5O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L12112S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP880L12152S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L12152S0O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L12152S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP880L12208S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L12208S0O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L12208S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP880L12208S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L12208S1O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L12208S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP880L12209S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P880L12209S9O0.localLedger k = some b → Target0880.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P880L12209S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0880Block0017
